import Midnight.SHA256.MultiBlock.WitnessCircuit
import Midnight.SHA256.Semantics.Inputs

/-! The per-byte input regions at any length: `Semantics.Inputs`' list-generic loop, with the
length-`n` wrappers. -/
namespace Midnight.SHA256.MultiBlock.Inputs
open Halo2 hiding Cell
open Midnight.SHA256 Semantics Semantics.Block Semantics.Inputs

abbrev Cell := WitnessCircuit.Cell
abbrev Cache := WitnessCircuit.Cache

theorem source_loop {n : Nat} (input : Vector (WitgenIR F 1) n) :
    MultiBlock.WitnessCircuit.assignBytes input = Semantics.Inputs.loop input.toList #[] := by
  have he : WitnessCircuit.enable 3 0 = Range.nativeLookup.enable [] 0 := by
    funext self
    simp only [WitnessCircuit.enable, Range.activation_three, circuit_norm]
    rfl
  unfold MultiBlock.WitnessCircuit.assignBytes Semantics.Inputs.loop appendAssigned assign byteRegion
  simp only [WitnessBuild.bind_assoc, WitnessBuild.pure_bind, WitnessBuild.bind_pure, he]
  change _ = forIn input.toArray.toList _ _
  rw [Array.forIn_toList]

/-- Byte `j` sits in region `self + j`, advice column 1, row 0. -/
theorem loop_output (items : List (WitgenIR F 1)) (initial : Array (AssignedCell F))
    (cache : Cache) (self : RegionIndex) :
    (Semantics.Inputs.loop items initial cache).output self =
      (initial ++ ((List.range items.length).map
        fun j => AssignedCell.of (self + j) 0 (⟨1⟩ : Column .advice)).toArray, cache) := by
  induction items generalizing initial self with
  | nil => simp; rfl
  | cons item items ih =>
    unfold Semantics.Inputs.loop at ih ⊢
    rw [WitnessBuild.forIn_yield_cons, WitnessBuild.bind_output,
      show (appendAssigned item initial cache).output self =
        (initial.push (.of self 0 (⟨1⟩ : Column .advice)), cache) from
        appendAssigned_output item initial cache self,
      show (appendAssigned item initial cache).nextRegionIndex self = self + 1 from rfl, ih]
    congr 1
    apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, List.length_cons,
      List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, List.append_assoc,
      List.singleton_append, Nat.add_zero, Nat.succ_eq_add_one]
    refine congrArg _ (congrArg _ (List.map_congr_left fun j _ => ?_))
    rw [Nat.add_assoc, Nat.add_comm 1 j]

attribute [local irreducible] MultiBlock.WitnessCircuit.assignBytes Semantics.Inputs.loop

theorem assignBytes_lawful {n : Nat} (input : Vector (WitgenIR F 1) n) :
    WitnessBuild.Lawful (MultiBlock.WitnessCircuit.assignBytes input) := by
  rw [source_loop]
  exact loop_lawful _ _

theorem assignBytes_sound {n : Nat} (input : Vector (WitgenIR F 1) n)
    (cache : Cache) (self : RegionIndex) (env : Placed Environment F)
    (ht : Range.ByteTable env.env)
    (hc : Constraints env.place env.env
      (((MultiBlock.WitnessCircuit.assignBytes input).run cache).operations self) self) :
    let output := ((MultiBlock.WitnessCircuit.assignBytes input).run cache).output self
    ByteInputs env output.1 ∧ output.1.size = n ∧ output.2 = cache := by
  rw [source_loop] at hc ⊢
  have h := loop_sound input.toList #[] cache self env ht (by simp [ByteInputs]) hc
  simpa [StateT.run] using h

theorem assignBytes_complete {n : Nat} (input : Vector (WitgenIR F 1) n)
    (cache : Cache) (self : RegionIndex) (env : Placed ProverEnvironment F)
    (ht : Range.ByteTable env.env.toEnvironment) (hb : HonestBytes env input.toList)
    (hw : ExtendsWitnesses env.place env.env
      (((MultiBlock.WitnessCircuit.assignBytes input).run cache).operations self) self) :
    Constraints env.place env.env.toEnvironment
      (((MultiBlock.WitnessCircuit.assignBytes input).run cache).operations self) self ∧
    (let output := ((MultiBlock.WitnessCircuit.assignBytes input).run cache).output self
     readArray env.toEnvironment output.1 = input.toArray.map (fun program => (program.eval env)[0]) ∧
       output.2 = cache) := by
  rw [source_loop] at hw ⊢
  have h := loop_complete input.toList #[] cache self env ht hb hw
  simpa only [readArray, Array.map_empty, Array.empty_append, Vector.toArray_toList, StateT.run] using h

theorem assignBytes_cell {n : Nat} (input : Vector (WitgenIR F 1) n) (cache : Cache)
    (self : RegionIndex) (i : Fin n) :
    ((MultiBlock.WitnessCircuit.assignBytes input cache).output self).1[i.val]! =
      AssignedCell.of (self + i.val) 0 (⟨1⟩ : Column .advice) := by
  rw [source_loop, loop_output]
  simp

end Midnight.SHA256.MultiBlock.Inputs
