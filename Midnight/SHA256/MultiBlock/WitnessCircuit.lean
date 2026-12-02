import Midnight.SHA256.WitnessCircuit

/-!
The stock Midnight SHA-256 synthesis at any message length, block loop included. It reuses the
single-block gadgets of `Midnight.SHA256.WitnessCircuit` and follows `Sha256Chip::sha256`
(`circuits/src/hash/sha256/sha256_chip.rs:557-580` at midnight-zk `1e39c120`): the IV, the padding,
then per block `block_from_bytes`, the message schedule, 64 rounds and `CompressionState::add`, whose
result is the next block's chaining state. Constants go through the shared cache, so only the first
block assigns the round constants.
-/
namespace Midnight.SHA256.MultiBlock.WitnessCircuit
open Halo2 hiding Cell
open Midnight.SHA256.WitnessCircuit

/-- One `assign_many_small` region per byte, as for 24 bytes. -/
def assignBytes {n : Nat} (input : Vector (WitgenIR F 1) n) : Build (Array Cell) := do
  let mut bytes := #[]
  for program in input.toArray do
    bytes := bytes.push (← region "assign_many_small" do
      enable 3 0
      let _ ← assignFixed ⟨10⟩ 0 8
      assignAdvice ⟨1⟩ 0 program)
  return bytes

/-- The number of zero bytes Rust's `pad` appends after `0x80`: `k / 8` with
`k = 512 - (bits + 65) mod 512`. -/
def zeroCount (bits : Nat) : Nat := (512 - (bits + 65) % 512) / 8

/-- The bit length as eight big-endian bytes, `u64::to_be_bytes`. -/
def lengthBytes (bits : Nat) : Array Nat :=
  #[56, 48, 40, 32, 24, 16, 8, 0].map fun shift => bits / 2 ^ shift % 256

/-- Rust's `pad`. The zero constant is assigned even when no zero byte is appended, as
`vec![x; 0]` still evaluates `x`. -/
def pad (bytes : Array Cell) : Build (Array Cell) := do
  let one ← constant 128
  let zero ← constant 0
  let mut output := bytes.push one ++ Array.replicate (zeroCount (8 * bytes.size)) zero
  for byte in lengthBytes (8 * bytes.size) do output := output.push (← constant byte)
  return output

/-- `CompressionState::add`: the same eight A/E preparations as `addStates`, keeping the
decomposed words so the sum can start the next block. -/
def addStatesFull (initial final : Compression) : Build Compression := do
  let x := plainState initial
  let y := plainState final
  let a ← prepareA #[x[0]!, y[0]!]
  let b ← prepareA #[x[1]!, y[1]!]
  let c ← prepareA #[x[2]!, y[2]!]
  let d ← prepareA #[x[3]!, y[3]!]
  let e ← prepareE #[x[4]!, y[4]!]
  let f ← prepareE #[x[5]!, y[5]!]
  let g ← prepareE #[x[6]!, y[6]!]
  let h ← prepareE #[x[7]!, y[7]!]
  return ⟨a, b.combined, c.combined, d.combined.plain, e, f.combined, g.combined, h.combined.plain⟩

/-- One compression of a 16-word block from a chaining state. -/
def compress (state : Compression) (block : Array Cell) : Build Compression := do
  let words ← messageSchedule block
  let mut current := state
  for i in [:64] do current ← compressionRound current Synthesis.roundConstants[i]! words[i]!
  addStatesFull state current

def body {n : Nat} (input : Vector (WitgenIR F 1) n) : Build (Array Cell) := do
  let bytes ← assignBytes input
  let mut state ← initialState
  let padded ← pad bytes
  for b in [:padded.size / 64] do
    let block ← blockFromBytes (padded.extract (64 * b) (64 * b + 64))
    state ← compress state block
  let mut outputs := #[]
  for word in plainState state do outputs := outputs ++ (← wordToBytes word)
  return outputs

/-- The 32 big-endian digest cells. -/
def synthesize {n : Nat} (input : Vector (WitgenIR F 1) n) : Circuit F (Array Cell) := do
  let (output, _) ← (body input).run []
  return output

/-- The preimage example at length `n`: public digest copies on instance column 1, then tables. -/
def preimageCircuit {n : Nat} (input : Vector (WitgenIR F 1) n) : Circuit F (Array Cell) := do
  let outputs ← synthesize input
  for i in [:outputs.size] do constrainInstance outputs[i]! ⟨1⟩ i
  shaTables
  return outputs

end Midnight.SHA256.MultiBlock.WitnessCircuit
