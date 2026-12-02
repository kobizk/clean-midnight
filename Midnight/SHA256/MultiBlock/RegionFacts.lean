import Midnight.SHA256.MultiBlock.CheckpointReduction
import Midnight.SHA256.Configure
import Lean

/-! Region-local structural facts of the 134-byte stages, checked by `cbv`: every region's
operations are registered with the configuration, its lookup activations are well formed, and its
advice and fixed writes hit distinct cells. Activations stay opaque and are discharged once, here. -/
namespace Midnight.SHA256.MultiBlock.RegionFacts
open Halo2 Lean Elab Command

/-- Fixed columns 0–15 and the nine equality-enabled columns of `configured`, in its order. -/
def fixedColumns : List (Column .fixed) := (List.range 16).map (⟨·⟩)
def permutationColumns : List AnyColumn :=
  [(⟨9⟩ : Column .fixed).toAny, (⟨0⟩ : Column .advice).toAny, (⟨1⟩ : Column .advice).toAny,
   (⟨2⟩ : Column .advice).toAny, (⟨3⟩ : Column .advice).toAny, (⟨4⟩ : Column .advice).toAny,
   (⟨0⟩ : Column .instance).toAny, (⟨1⟩ : Column .instance).toAny, (⟨5⟩ : Column .advice).toAny]

def fixedWrite : RegionOperation F → List (Column .fixed × Nat)
  | .assignFixed column row _ => [(column, row)]
  | _ => []

/-- What every region must satisfy. The data path emits only regions, so anything else fails. -/
def RegionOK : Operation F → Prop
  | .region _ body =>
      body.Forall (RegionOperation.KeygenRegistered cleanGates cleanLookups fixedColumns
        permutationColumns) ∧
      body.Forall RegionOperation.LookupActivationWellFormed ∧
      (body.flatMap RegionOperation.adviceWrites).Nodup ∧ (body.flatMap fixedWrite).Nodup ∧
      (body.flatMap fixedWrite).all (fun write => write.1.index < 11) = true
  | _ => False

section Rules
variable {α β : Type}

theorem forall_cons (p : α → Prop) (a : α) (l : List α) :
    List.Forall p (a :: l) = (p a ∧ List.Forall p l) := by
  cases l <;> simp [List.Forall]
theorem forall_nil (p : α → Prop) : List.Forall p [] = True := rfl
theorem flatMap_cons (f : α → List β) (a : α) (l : List α) :
    List.flatMap f (a :: l) = List.append (f a) (List.flatMap f l) := rfl
theorem flatMap_nil (f : α → List β) : List.flatMap f [] = [] := rfl
theorem append_assoc (a b c : List α) :
    List.append (List.append a b) c = List.append a (List.append b c) := List.append_assoc a b c
theorem nodup_cons [BEq α] [LawfulBEq α] (a : α) (l : List α) :
    List.Nodup (a :: l) = (l.elem a = false ∧ List.Nodup l) := by
  apply propext
  rw [List.nodup_cons]
  constructor
  · intro ⟨h, t⟩
    exact ⟨by simpa [List.elem_eq_mem] using h, t⟩
  · intro ⟨h, t⟩
    exact ⟨by simpa [List.elem_eq_mem] using h, t⟩
theorem nodup_nil : List.Nodup ([] : List α) = True := by simp
theorem all_cons (p : α → Bool) (a : α) (l : List α) : List.all (a :: l) p = (p a && List.all l p) := rfl
theorem all_nil (p : α → Bool) : List.all [] p = true := rfl
theorem and_true (p : Prop) : (p ∧ True) = p := by simp
theorem true_and (p : Prop) : (True ∧ p) = p := by simp
theorem true_eq_true : (true = true) = True := by simp
theorem false_eq_false : (false = false) = True := by simp

end Rules

theorem activation_registered (fc : List (Column .fixed)) (pc : List AnyColumn) (s r : Nat)
    (rest : RegionOperations F) :
    List.Forall (RegionOperation.KeygenRegistered cleanGates cleanLookups fc pc)
      (List.append (activation s r) rest) =
    List.Forall (RegionOperation.KeygenRegistered cleanGates cleanLookups fc pc) rest := by
  change List.Forall _ (activation s r ++ rest) = _
  apply propext
  rw [List.forall_append]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [List.forall_iff_forall_mem]
  intro op member
  simp only [activation, List.mem_append, List.mem_map, List.mem_filter] at member
  rcases member with ⟨gate, ⟨hg, _⟩, rfl⟩ | ⟨lookup, ⟨hl, _⟩, rfl⟩
  · exact hg
  · exact hl

theorem activation_lookups (s r : Nat) (rest : RegionOperations F) :
    List.Forall RegionOperation.LookupActivationWellFormed (List.append (activation s r) rest) =
      List.Forall RegionOperation.LookupActivationWellFormed rest := by
  change List.Forall _ (activation s r ++ rest) = _
  apply propext
  rw [List.forall_append]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [List.forall_iff_forall_mem]
  intro op member
  simp only [activation, List.mem_append, List.mem_map, List.mem_filter] at member
  rcases member with ⟨gate, _, rfl⟩ | ⟨lookup, ⟨_, hs⟩, rfl⟩
  · trivial
  · have hs' : lookup.masterSelector.index = s := by simpa using hs
    refine ⟨?_, ?_⟩
    · simp [SelectorEnabledAtIndex, hs']
    · simp [List.Forall, hs']

theorem activation_advice (s r : Nat) (rest : RegionOperations F) :
    List.flatMap RegionOperation.adviceWrites (List.append (activation s r) rest) =
      List.flatMap RegionOperation.adviceWrites rest := by
  change List.flatMap _ (activation s r ++ rest) = _
  rw [List.flatMap_append]
  have : List.flatMap RegionOperation.adviceWrites (activation s r) = [] := by
    simp only [activation, List.flatMap_append, List.flatMap_map]
    simp [RegionOperation.adviceWrites]
  rw [this, List.nil_append]

theorem activation_fixed (s r : Nat) (rest : RegionOperations F) :
    List.flatMap fixedWrite (List.append (activation s r) rest) = List.flatMap fixedWrite rest := by
  change List.flatMap _ (activation s r ++ rest) = _
  rw [List.flatMap_append]
  have : List.flatMap fixedWrite (activation s r) = [] := by
    simp only [activation, List.flatMap_append, List.flatMap_map]
    simp [fixedWrite]
  rw [this, List.nil_append]

theorem fixed_reg (g : List (Gate F)) (l : List (LookupArgument F)) (fc : List (Column .fixed))
    (pc : List AnyColumn) (c : Column .fixed) (r : Nat) (v : F) :
    RegionOperation.KeygenRegistered g l fc pc (.assignFixed c r v) = (decide (c ∈ fc) = true) := by
  simp [RegionOperation.KeygenRegistered]
theorem equal_reg (g : List (Gate F)) (l : List (LookupArgument F)) (fc : List (Column .fixed))
    (pc : List AnyColumn) (a b : Cell) :
    RegionOperation.KeygenRegistered g l fc pc (.constrainEqual a b) =
      ((decide (a.column ∈ pc) && decide (b.column ∈ pc)) = true) := by
  simp [RegionOperation.KeygenRegistered]
theorem advice_reg (g : List (Gate F)) (l : List (LookupArgument F)) (fc : List (Column .fixed))
    (pc : List AnyColumn) (c : Column .advice) (r : Nat) (p : WitgenIR F 1) :
    RegionOperation.KeygenRegistered g l fc pc (.assignAdvice c r p) = True := rfl

/-- The `cbv` setup for region facts: the checkpoint setup plus the rules above. -/
elab "multiblock_region_attributes" : command => do
  elabCommand (← `(command| attribute [local cbv_opaque] WitnessCircuit.blockFromBytes WitnessCircuit.constant
      BLS12_381.instFieldScalarField ZMod.instField ZMod.commRing
      Midnight.SHA256.activation Midnight.SHA256.byteRangeRows Midnight.SHA256.spreadRows
      List.map List.append Nat.add cleanGates cleanLookups List.Forall List.flatMap
      RegionOperation.KeygenRegistered))
  elabCommand (← `(command| attribute [local cbv_eval] Semantics.LinearNormalization.blockFromBytes_eq
      Semantics.LinearNormalization.constant_eq List.map_cons List.map_nil
      Semantics.SourceRelocation.Rules.nat_add_assoc Semantics.SourceRelocation.Rules.nat_add_zero
      Semantics.SourceRelocation.Rules.map_append Semantics.SourceRelocation.Rules.nil_append
      Semantics.SourceRelocation.Rules.cons_append Semantics.SourceRelocation.Rules.append_nil
      Semantics.SourceRelocation.Rules.nat_add_left_eq Semantics.SourceRelocation.Rules.nat_add_self_eq
      Semantics.SourceRelocation.Rules.nat_self_add_eq
      Midnight.SHA256.MultiBlock.RegionFacts.forall_cons Midnight.SHA256.MultiBlock.RegionFacts.forall_nil
      Midnight.SHA256.MultiBlock.RegionFacts.flatMap_cons Midnight.SHA256.MultiBlock.RegionFacts.flatMap_nil
      Midnight.SHA256.MultiBlock.RegionFacts.append_assoc Midnight.SHA256.MultiBlock.RegionFacts.nodup_cons
      Midnight.SHA256.MultiBlock.RegionFacts.nodup_nil Midnight.SHA256.MultiBlock.RegionFacts.and_true
      Midnight.SHA256.MultiBlock.RegionFacts.all_cons Midnight.SHA256.MultiBlock.RegionFacts.all_nil
      Midnight.SHA256.MultiBlock.RegionFacts.true_and Midnight.SHA256.MultiBlock.RegionFacts.true_eq_true
      Midnight.SHA256.MultiBlock.RegionFacts.false_eq_false
      Midnight.SHA256.MultiBlock.RegionFacts.activation_registered
      Midnight.SHA256.MultiBlock.RegionFacts.activation_lookups
      Midnight.SHA256.MultiBlock.RegionFacts.activation_advice
      Midnight.SHA256.MultiBlock.RegionFacts.activation_fixed
      Midnight.SHA256.MultiBlock.RegionFacts.fixed_reg Midnight.SHA256.MultiBlock.RegionFacts.equal_reg
      Midnight.SHA256.MultiBlock.RegionFacts.advice_reg))

end Midnight.SHA256.MultiBlock.RegionFacts
