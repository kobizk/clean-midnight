import Midnight.SHA256.MultiBlock.CheckpointReduction
import Midnight.SHA256.Semantics.StructuralPlacement
import Midnight.SHA256.MultiBlock.CheckpointData

/-! The `cbv` setup for stage shapes: the checkpoint setup, with a region's shape read off its
operations' footprints and an activation's footprints from the configured selector indices
(`StructuralPlacement.activation_shapes`), so neither the gates nor any witness value is evaluated. -/
namespace Midnight.SHA256.MultiBlock.CheckpointShapeReduction
open Halo2 Lean Elab Command Midnight.Chips.SynthesisShapePlacement

theorem region_summarize (ops : RegionOperations F) :
    Midnight.Math.FloorPlanner.SimpleShapes.region ops = summarize (ops.map footprint) :=
  (summarize_map ops).symm

theorem activation_footprints (selector row : Nat) :
    (SHA256.activation selector row).map footprint =
      Semantics.StructuralPlacement.activationShapes selector row :=
  Semantics.StructuralPlacement.activation_shapes selector row

elab "multiblock_shape_attributes" : command => do
  elabCommand (← `(command| attribute [local cbv_opaque] WitnessCircuit.blockFromBytes WitnessCircuit.constant
      BLS12_381.instFieldScalarField ZMod.instField ZMod.commRing
      Midnight.SHA256.activation Midnight.SHA256.byteRangeRows Midnight.SHA256.spreadRows
      List.map List.append Nat.add Midnight.Math.FloorPlanner.SimpleShapes.region))
  elabCommand (← `(command| attribute [local cbv_eval] Semantics.LinearNormalization.blockFromBytes_eq
      Semantics.LinearNormalization.constant_eq List.map_cons List.map_nil
      Semantics.SourceRelocation.Rules.nat_add_assoc Semantics.SourceRelocation.Rules.nat_add_zero
      Semantics.SourceRelocation.Rules.map_append Semantics.SourceRelocation.Rules.nil_append
      Semantics.SourceRelocation.Rules.cons_append Semantics.SourceRelocation.Rules.append_nil
      Semantics.SourceRelocation.Rules.nat_add_left_eq Semantics.SourceRelocation.Rules.nat_add_self_eq
      Semantics.SourceRelocation.Rules.nat_self_add_eq
      Midnight.SHA256.MultiBlock.CheckpointShapeReduction.region_summarize
      Midnight.SHA256.MultiBlock.CheckpointShapeReduction.activation_footprints))

end Midnight.SHA256.MultiBlock.CheckpointShapeReduction
