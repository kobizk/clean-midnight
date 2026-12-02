import Midnight.SHA256.MultiBlock.WitnessCircuit
import Midnight.SHA256.Semantics.Feedforward

/-! `CompressionState::add` keeps the decomposed sum, so it represents the next chaining state,
not only the eight digest words that `addStates` returns. -/
namespace Midnight.SHA256.MultiBlock.Chaining
open Halo2 hiding Cell
open Midnight.SHA256 Midnight.SHA256.WitnessCircuit WitnessBuild
open Semantics Semantics.Initialize Semantics.RoundGadgets Semantics.PrepareCircuit
open Semantics.Feedforward

attribute [local irreducible] WitnessCircuit.prepareA WitnessCircuit.prepareE

theorem addStatesFull_lawful (initial final : Compression) :
    Lawful (MultiBlock.WitnessCircuit.addStatesFull initial final) := by
  unfold MultiBlock.WitnessCircuit.addStatesFull
  refine lawful_bind (prepareA_lawful _) fun _ => ?_
  refine lawful_bind (prepareA_lawful _) fun _ => ?_
  refine lawful_bind (prepareA_lawful _) fun _ => ?_
  refine lawful_bind (prepareA_lawful _) fun _ => ?_
  refine lawful_bind (prepareE_lawful _) fun _ => ?_
  refine lawful_bind (prepareE_lawful _) fun _ => ?_
  refine lawful_bind (prepareE_lawful _) fun _ => ?_
  refine lawful_bind (prepareE_lawful _) fun _ => ?_
  exact lawful_pure _

section Sound
variable {initial final : Compression} {x y : Vector Nat 8} {env : Placed Environment F}
  (table : Gates.SpreadTable env.env) (hx : StateRep env initial x) (hy : StateRep env final y)
include table hx hy

private theorem stepA (i : Nat) (hi : i < 8) :
    Sound env (WitnessCircuit.prepareA (terms initial final i))
      (fun word => ARep env.place env.env word (expected x y)[i]) := by
  have h := prepareA_action env table (terms initial final i) (by simp [terms])
    (terms_bounded initial final x y env hx hy i hi)
  rwa [terms_sum initial final x y env hx hy i hi] at h

private theorem stepE (i : Nat) (hi : i < 8) :
    Sound env (WitnessCircuit.prepareE (terms initial final i))
      (fun word => ERep env.place env.env word (expected x y)[i]) := by
  have h := prepareE_action env table (terms initial final i) (by simp [terms])
    (terms_bounded initial final x y env hx hy i hi)
  rwa [terms_sum initial final x y env hx hy i hi] at h

theorem addStatesFull_sound :
    Sound env (MultiBlock.WitnessCircuit.addStatesFull initial final)
      (fun state => StateRep env state (expected x y)) := by
  unfold MultiBlock.WitnessCircuit.addStatesFull
  refine sound_bind (prepareA_lawful _) (stepA table hx hy 0 (by decide)) fun a ra => ?_
  refine sound_bind (prepareA_lawful _) (stepA table hx hy 1 (by decide)) fun b rb => ?_
  refine sound_bind (prepareA_lawful _) (stepA table hx hy 2 (by decide)) fun c rc => ?_
  refine sound_bind (prepareA_lawful _) (stepA table hx hy 3 (by decide)) fun d rd => ?_
  refine sound_bind (prepareE_lawful _) (stepE table hx hy 4 (by decide)) fun e re => ?_
  refine sound_bind (prepareE_lawful _) (stepE table hx hy 5 (by decide)) fun f rf => ?_
  refine sound_bind (prepareE_lawful _) (stepE table hx hy 6 (by decide)) fun g rg => ?_
  refine sound_bind (prepareE_lawful _) (stepE table hx hy 7 (by decide)) fun h rh => ?_
  exact sound_pure env _ _ ⟨ra, pairRep_of_ARep rb, pairRep_of_ARep rc, (pairRep_of_ARep rd).1,
    re, pairRep_of_ERep rf, pairRep_of_ERep rg, (pairRep_of_ERep rh).1⟩

end Sound

section Complete
variable {initial final : Compression} {x y : Vector Nat 8} {env : Placed ProverEnvironment F}
  (table : Gates.SpreadTable env.env.toEnvironment)
  (hx : StateRep env.toEnvironment initial x) (hy : StateRep env.toEnvironment final y)
include table hx hy

private theorem stepA_complete (i : Nat) (hi : i < 8) :
    Complete env (WitnessCircuit.prepareA (terms initial final i))
      (fun word => ARep env.place env.env.toEnvironment word (expected x y)[i]) := by
  have h := prepareA_action_complete env table (terms initial final i) (by simp [terms])
    (terms_bounded initial final x y env.toEnvironment hx hy i hi)
  have sum : ((terms initial final i).toList.map (cellValue env.place env.env.toEnvironment)).sum %
      2 ^ 32 = (expected x y)[i] := terms_sum initial final x y env.toEnvironment hx hy i hi
  rwa [sum] at h

private theorem stepE_complete (i : Nat) (hi : i < 8) :
    Complete env (WitnessCircuit.prepareE (terms initial final i))
      (fun word => ERep env.place env.env.toEnvironment word (expected x y)[i]) := by
  have h := prepareE_action_complete env table (terms initial final i) (by simp [terms])
    (terms_bounded initial final x y env.toEnvironment hx hy i hi)
  have sum : ((terms initial final i).toList.map (cellValue env.place env.env.toEnvironment)).sum %
      2 ^ 32 = (expected x y)[i] := terms_sum initial final x y env.toEnvironment hx hy i hi
  rwa [sum] at h

theorem addStatesFull_complete :
    Complete env (MultiBlock.WitnessCircuit.addStatesFull initial final)
      (fun state => StateRep env.toEnvironment state (expected x y)) := by
  unfold MultiBlock.WitnessCircuit.addStatesFull
  refine complete_bind (prepareA_lawful _) (stepA_complete table hx hy 0 (by decide))
    fun a ra => ?_
  refine complete_bind (prepareA_lawful _) (stepA_complete table hx hy 1 (by decide))
    fun b rb => ?_
  refine complete_bind (prepareA_lawful _) (stepA_complete table hx hy 2 (by decide))
    fun c rc => ?_
  refine complete_bind (prepareA_lawful _) (stepA_complete table hx hy 3 (by decide))
    fun d rd => ?_
  refine complete_bind (prepareE_lawful _) (stepE_complete table hx hy 4 (by decide))
    fun e re => ?_
  refine complete_bind (prepareE_lawful _) (stepE_complete table hx hy 5 (by decide))
    fun f rf => ?_
  refine complete_bind (prepareE_lawful _) (stepE_complete table hx hy 6 (by decide))
    fun g rg => ?_
  refine complete_bind (prepareE_lawful _) (stepE_complete table hx hy 7 (by decide))
    fun h rh => ?_
  exact complete_pure env _ _ ⟨ra, pairRep_of_ARep rb, pairRep_of_ARep rc,
    (pairRep_of_ARep rd).1, re, pairRep_of_ERep rf, pairRep_of_ERep rg, (pairRep_of_ERep rh).1⟩

end Complete

end Midnight.SHA256.MultiBlock.Chaining
