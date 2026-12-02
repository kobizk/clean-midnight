import Midnight.SHA256.MultiBlock.Body
import Midnight.SHA256.Semantics.WitnessCheckpointProgram

/-! The 134-byte body as named loops over the checkpoint steps: blocks, schedule, rounds, digest. -/
namespace Midnight.SHA256.MultiBlock.CheckpointProgram
open Halo2 hiding Cell
open Midnight.SHA256 Midnight.SHA256.WitnessCircuit WitnessBuild Semantics.WitnessCheckpointProgram

def blockStep (padded : Array Cell) (b : Nat) (state : Compression) : Build Compression := do
  let block ← blockFromBytes (padded.extract (64 * b) (64 * b + 64))
  MultiBlock.WitnessCircuit.compress state block

private theorem range_size (k : Nat) : List.range' 0 [:k].size = List.range k := by
  simp [List.range'_eq_map_range]

theorem compress_eq (state : Compression) (block : Array Cell) :
    MultiBlock.WitnessCircuit.compress state block = (do
      let words ← schedule block
      let final ← (List.range 64).foldlM (fun value item => roundStep words item value) state
      MultiBlock.WitnessCircuit.addStatesFull state final) := by
  simp only [← forIn_yield_fold]
  unfold MultiBlock.WitnessCircuit.compress roundStep
  simp only [schedule_eq, Std.Legacy.Range.forIn_eq_forIn_range', range_size]

def program {n : Nat} (input : Vector (WitgenIR F 1) n) : Build (Array Cell) := do
  let bytes ← MultiBlock.WitnessCircuit.assignBytes input
  let initial ← initialState
  let padded ← MultiBlock.WitnessCircuit.pad bytes
  let final ← (List.range (padded.size / 64)).foldlM
    (fun value item => blockStep padded item value) initial
  (plainState final).toList.foldlM (fun output word => serializeStep word output) #[]

theorem source_body {n : Nat} (input : Vector (WitgenIR F 1) n) :
    MultiBlock.WitnessCircuit.body input = program input := by
  unfold program
  simp only [← forIn_yield_fold]
  unfold MultiBlock.WitnessCircuit.body blockStep serializeStep
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size, Array.forIn_toList, bind_assoc,
    pure_bind, bind_pure]

end Midnight.SHA256.MultiBlock.CheckpointProgram
