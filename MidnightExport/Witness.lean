import MidnightExport.Export
import Clean.Circuit.WitnessExport
import Clean.Halo2.WitnessExecution
import Midnight.SHA256.WitnessInitial
import Std.Data.TreeMap

/-! The witness program of a SHA-256 contract circuit, for a prover without Lean
(`scripts/vk-export --witgen`, Rust's `examples/prove.rs`): `witgen.json` holds the contract's
flattened assignments (`Operations.assignments`) at the key's placement together with the seeded
fixed tables and explicit `assignFixed` cells matching `Rust.initial`. The export checks that every
assignment lies in the supported `FExpr`/`U64Expr` fragment and that every `.advice` cell read was
written by an earlier assignment (non-advice `.fixed` and `.instance` reads come from the seeded
initial environment); idempotent/equal-valued rewrites are allowed and checked for consistency.

For each message it also evaluates them in Lean into `prove/HEX/witness.json`, a cross-check for
Rust's interpreter. Written cells are kept in a tree: `Execute.run`'s closure chain reads in
linear time. -/

namespace Midnight.Export.Witness
open Lean Halo2 Midnight.Keygen Midnight.Chips

attribute [local instance] lexOrd

abbrev Cells := Std.TreeMap Fast.Key F
abbrev FixedTables := Std.TreeMap Nat (Array F)

/-- Loaded nonempty lookup tables from `ops`, keeping the first nonempty load per fixed column
(matching `Rust.tableValues`). -/
def fixedTables (ops : Operations F) : FixedTables :=
  ops.foldl (init := ∅) fun tables op =>
    match op with
    | .loadTable table values =>
        if values.isEmpty || tables.contains table.inner.index then tables
        else tables.insert table.inner.index values.toArray
    | _ => tables

/-- Explicit `assignFixed` cells in `ops` at placement `place`, deduplicated per `(column, row)`
and checked for value agreement (matching `Rust.regionFixedValue`). -/
def fixedCells (place : RegionIndex → Nat) (ops : Operations F) :
    Except String (Array (Nat × Nat × F) × Cells) := do
  let mut self : RegionIndex := 0
  let mut entries : Array (Nat × Nat × F) := #[]
  let mut cells : Cells := ∅
  for op in ops do
    match op with
    | .region _ body =>
      for rop in body do
        match rop with
        | .assignFixed col row v =>
          let absRow := place self + row
          let key := Fast.key (col.toAny, (absRow : Int))
          match cells.get? key with
          | some prev =>
            unless prev == v do
              throw s!"fixed cell ({col.index}, {absRow}) assigned conflicting values"
          | none =>
            entries := entries.push (col.index, absRow, v)
            cells := cells.insert key v
        | _ => pure ()
      self := self + 1
    | _ => pure ()
  return (entries, cells)

/-- Prover environment matching `Rust.initial` plus the cells written so far: seeded fixed tables
(with row-0 default fill) and explicit `assignFixed` cells, public SHA-256 digest on instance
column 1 rows `0..31`, and written advice cells. -/
def environment (tables : FixedTables) (cells : Cells) (digest : Vector Nat 32)
    (usableRows : Nat) (hint : ProverHint F) : ProverEnvironment F where
  get column row := match column.kind with
    | .advice => cells.getD (Fast.key (column, row)) 0
    | .fixed =>
      if row < 0 then 0 else
        match tables.get? column.index with
        | some values =>
          if h : row.toNat < values.size then values[row.toNat] else values[0]!
        | none => cells.getD (Fast.key (column, row)) 0
    | .instance =>
      if column.index = 1 ∧ 0 ≤ row ∧ row.toNat < 32 then
        (digest.toArray[row.toNat]! : F)
      else 0
  usableRows := usableRows
  hint := hint

/-- Sequential witness execution matching `Execute.run` from `Rust.initial`. Verifies that any
repeat write to an already-written cell (or loaded table cell) produces the exact same value, and
returns the final cell map together with the deduplicated advice writes `(column, row, value)` in
first-write order. -/
def run (place : RegionIndex → Nat) (tables : FixedTables) (initialFixed : Cells)
    (digest : Vector Nat 32) (usableRows : Nat) (hint : ProverHint F)
    (assignments : List (Assignment F)) : Except String (Cells × Array (Nat × Int × F)) := do
  let mut cells := initialFixed
  let mut advice : Array (Nat × Int × F) := #[]
  for a in assignments do
    let key := Fast.key a.destination
    let value := (a.program.eval ⟨place, environment tables cells digest usableRows hint⟩)[0]
    let (column, row) := a.destination
    if column.kind == .fixed && row ≥ 0 then
      if let some values := tables.get? column.index then
        let expected := if h : row.toNat < values.size then values[row.toNat] else values[0]!
        unless expected == value do
          throw s!"fixed cell ({column.index}, {row}) conflicts with loaded table"
    match cells.get? key with
    | some prev =>
      unless prev == value do
        throw s!"cell {key} overwritten with conflicting value"
    | none =>
      cells := cells.insert key value
      if column.kind == .advice then
        advice := advice.push (column.index, row, value)
  return (cells, advice)

/-- Check that no assignment targets an instance column and every `.advice` cell read by an
assignment was written by an earlier assignment. Non-advice (`.fixed` and `.instance`) reads are
always permitted because they are seeded by `Rust.initial`; repeated writes to the same cell are
permitted here and checked for value consistency during execution. -/
def orderedAdviceReads (place : RegionIndex → Nat) (assignments : List (Assignment F)) : Bool := Id.run do
  let mut writtenAdvice : Std.TreeSet Fast.Key := ∅
  for a in assignments do
    if a.destination.1.kind == .instance then
      return false
    let ok := Witgen.readsAccepted
      (fun cell =>
        let addr := AssignedCell.address place cell
        addr.1.kind != .advice || writtenAdvice.contains (Fast.key addr))
      (Witgen.programReads a.program)
    if !ok then
      return false
    if a.destination.1.kind == .advice then
      writtenAdvice := writtenAdvice.insert (Fast.key a.destination)
  return true

mutual

private def fExprToJson [ToJson F] (enc : AssignedCell F → Json) : FExpr F → Except String Json
  | .expr e => pure (Json.mkObj [("type", "expr"), ("expr", enc e)])
  | .const c => pure (Json.mkObj [("type", "const"), ("value", Lean.toJson c)])
  | .add x y => return Json.mkObj [("type", "add"), ("lhs", ← fExprToJson enc x), ("rhs", ← fExprToJson enc y)]
  | .mul x y => return Json.mkObj [("type", "mul"), ("lhs", ← fExprToJson enc x), ("rhs", ← fExprToJson enc y)]
  | .inv x => return Json.mkObj [("type", "inv"), ("arg", ← fExprToJson enc x)]
  | .ofU64 n => return Json.mkObj [("type", "ofU64"), ("arg", ← u64ExprToJson enc n)]
  | .hintGet key n row col => return Json.mkObj [("type", "hintGet"),
      ("table", Lean.toJson key), ("width", Lean.toJson n),
      ("row", ← u64ExprToJson enc row), ("col", Lean.toJson col.val)]
  | .localVar _ => throw "unsupported witness field node: localVar"
  | .ite _ _ _ => throw "unsupported witness field node: ite"
  | .listGet _ _ => throw "unsupported witness field node: listGet"
  | .dataGet _ _ _ _ => throw "unsupported witness field node: dataGet"

private def u64ExprToJson [ToJson F] (enc : AssignedCell F → Json) : U64Expr F → Except String Json
  | .const n => pure (Json.mkObj [("type", "const"), ("value", Lean.toJson n.toNat)])
  | .val x => return Json.mkObj [("type", "val"), ("arg", ← fExprToJson enc x)]
  | .add x y => return Json.mkObj [("type", "add"), ("lhs", ← u64ExprToJson enc x), ("rhs", ← u64ExprToJson enc y)]
  | .mul x y => return Json.mkObj [("type", "mul"), ("lhs", ← u64ExprToJson enc x), ("rhs", ← u64ExprToJson enc y)]
  | .div x y => return Json.mkObj [("type", "div"), ("lhs", ← u64ExprToJson enc x), ("rhs", ← u64ExprToJson enc y)]
  | .mod x y => return Json.mkObj [("type", "mod"), ("lhs", ← u64ExprToJson enc x), ("rhs", ← u64ExprToJson enc y)]
  | .land x y => return Json.mkObj [("type", "and"), ("lhs", ← u64ExprToJson enc x), ("rhs", ← u64ExprToJson enc y)]
  | .lor x y => return Json.mkObj [("type", "or"), ("lhs", ← u64ExprToJson enc x), ("rhs", ← u64ExprToJson enc y)]
  | .lxor x y => return Json.mkObj [("type", "xor"), ("lhs", ← u64ExprToJson enc x), ("rhs", ← u64ExprToJson enc y)]
  | .shiftL x y => return Json.mkObj [("type", "shiftLeft"), ("lhs", ← u64ExprToJson enc x), ("rhs", ← u64ExprToJson enc y)]
  | .shiftR x y => return Json.mkObj [("type", "shiftRight"), ("lhs", ← u64ExprToJson enc x), ("rhs", ← u64ExprToJson enc y)]
  | .idx => throw "unsupported witness u64 node: idx"
  | .localVar _ => throw "unsupported witness u64 node: localVar"
  | .ite _ _ _ => throw "unsupported witness u64 node: ite"

end

/-- An assignment as `[kind, column, row, program]`, in upstream Clean's expression schema with
cells at absolute rows and constants as decimal strings. Rejects programs outside the fragment
implemented by `examples/prove.rs`. -/
def assignmentJson (place : RegionIndex → Nat) (a : Assignment F) : Except String Json := do
  let .ir [] (.lit es) := a.program | throw "witness program outside the admitted fragment"
  let some e := es.toList.head? | throw "empty witness program"
  letI : ToJson F := ⟨fun c => toString (scalarNat c)⟩
  let cell (c : AssignedCell F) :=
    let (kind, column, row) := Fast.key (AssignedCell.address place c)
    Json.mkObj [("kind", kind), ("column", column), ("row", row)]
  let (kind, column, row) := Fast.key a.destination
  return Json.arr #[kind, column, row, ← fExprToJson cell e]

/-- Validate and serialize `ops` at placement `starts` into the `witgen.json` payload, returning
the JSON alongside the seeded fixed tables and fixed cells for Lean's evaluation cross-check. -/
def buildWitgen (ops : Operations F) (starts : List Nat) (placement : String) :
    Except String (Json × FixedTables × Cells) := do
  let place : RegionIndex → Nat := fun region => starts.toArray[region]!
  let assignments := Operations.assignments place ops 0
  unless orderedAdviceReads place assignments do
    throw "witness assignments read an unwritten advice cell or write an instance cell"
  let program ← assignments.toArray.mapM (assignmentJson place)
  let tables := fixedTables ops
  let fixedTablesJson := Json.mkObj (tables.toList.map fun (col, vals) =>
    (toString col, Json.arr (vals.map fun v => toJson (toString (scalarNat v)))))
  let (fixedEntries, initialFixed) ← fixedCells place ops
  let fixedCellsJson := Json.arr (fixedEntries.map fun (col, row, v) =>
    Json.arr #[col, row, toString (scalarNat v)])
  let json := Json.mkObj [
    ("schema", "midnight-vk-export-witgen-v1"), ("region_starts", toJson starts),
    ("contract_placement", placement),
    ("hint", Json.mkObj [("key", SHA256.Semantics.Preimage.hintKey), ("width", 24)]),
    ("fixed_tables", fixedTablesJson), ("fixed_cells", fixedCellsJson),
    ("assignments", Json.arr program)]
  return (json, tables, initialFixed)

def parseMessage (hex : String) : Except String SHA256.Spec.Message := do
  let digit (c : Char) : Except String Nat :=
    if '0' ≤ c ∧ c ≤ '9' then pure (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
    else throw s!"message {hex}: not lowercase hex"
  let cs := hex.toList
  unless cs.length = 48 do throw s!"message {hex}: not 24 bytes"
  let bytes ← (List.range 24).mapM fun i => return 16 * (← digit cs[2 * i]!) + (← digit cs[2 * i + 1]!)
  return Vector.ofFn fun i => bytes[i.val]!

/-- `OUT/witgen.json`, then `OUT/prove/HEX/witness.json` for each message HEX (every advice
assignment as `[column, absolute row, value]`, in first-write order). `contract` is the contract's
own placement when it uses this planner, so `contract_placement` says whether the witness is the
contract's `generated`. -/
def main (source : CS) (k : Nat) (ops : Operations F) (planner : Layout.Planner) (contract : Option (List Nat))
    (args : List String) : IO UInt32 := do
  let out :: hexes := args | throw (IO.userError "usage: OUT_DIR HEX...")
  let out : System.FilePath := out
  let messages ← hexes.mapM fun hex => return (hex, ← IO.ofExcept (parseMessage hex))
  let start ← IO.monoMsNow
  let starts := (layout source ops k planner).regionStarts
  let place : RegionIndex → Nat := fun region => starts.toArray[region]!
  let assignments := Operations.assignments place ops 0
  -- Rust's stream may add an instance read before an otherwise unassigned instance-copied cell.
  unless (Operations.assignments place (Canonical.rustOps source ops) 0).map (·.destination) ==
      assignments.map (·.destination) do
    throw (IO.userError "the key's stream assigns cells the contract's does not")
  let usableRows := 2 ^ k - source.blindingFactors - 1
  for (column, row) in assignments.map (·.destination) do
    if column.kind == .advice && (column.index ≥ source.numAdvice || row < 0 || row.toNat ≥ usableRows) then
      throw (IO.userError s!"advice cell {column.index} {row} outside {source.numAdvice} columns, {usableRows} rows")
  let placement := if contract == some starts then "same" else "differs"
  let (witgen, tables, initialFixed) ← IO.ofExcept (buildWitgen ops starts placement)
  IO.FS.writeFile (out / "witgen.json") witgen.compress
  let planned ← IO.monoMsNow
  IO.println s!"witgen: {assignments.length} assignments, contract placement {placement}, exported in {planned - start} ms"
  for (hex, message) in messages do
    let t0 ← IO.monoMsNow
    let digest := SHA256.Spec.digest message
    let (_, adviceEntries) ← IO.ofExcept (run place tables initialFixed digest usableRows
      (SHA256.WitnessInitial.hintFor message) assignments)
    let advice := adviceEntries.map fun (col, row, val) =>
      Json.arr #[col, row, toString (scalarNat val)]
    let t1 ← IO.monoMsNow
    let dir := out / "prove" / hex
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "witness.json") (Json.mkObj [
      ("schema", "midnight-vk-export-witness-v1"), ("message", toJson message.toArray), ("digest", toJson digest.toArray),
      ("region_starts", toJson starts), ("contract_placement", placement), ("advice", Json.arr advice),
      ("ms", Json.mkObj [("witness", t1 - t0)])]).compress
    IO.println s!"witness {hex}: {advice.size} advice cells in {t1 - t0} ms"
  return 0

end Midnight.Export.Witness
