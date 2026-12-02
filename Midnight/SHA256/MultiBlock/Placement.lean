import Midnight.SHA256.MultiBlock.CheckpointPlacement
import Clean.Halo2.Keygen.FloorPlanner.V1Correctness

/-! The 134-byte synthesis is the composed checked stages, so its region shapes are `bodyShapes`
and the Simple planner places it in 5,745 rows. -/
namespace Midnight.SHA256.MultiBlock.Placement
open Halo2 Halo2.FloorPlanner Midnight.Math.FloorPlanner Midnight.SHA256.MultiBlock.Checkpoints

private theorem run_of_checked {α : Type} (action : WitnessCircuit.Build α)
    (before : WitnessCheckpoint.Cursor) (output : α) (after : WitnessCheckpoint.Cursor)
    (ops : Operations F) (checked : WitnessCheckpoint.Checked id action before output after ops) :
    action before.1 before.2 = ((output, after.1), (ops, after.2)) := by
  have exactRun := checked []
  change (action before.1 before.2).1.1 = output ∧
    ((action before.1 before.2).1.2, (action before.1 before.2).2.2) = after ∧
    (action before.1 before.2).2.1 = ops at exactRun
  have cache : (action before.1 before.2).1.2 = after.1 :=
    congrArg (fun position : WitnessCheckpoint.Cursor => position.1) exactRun.2.1
  have next : (action before.1 before.2).2.2 = after.2 :=
    congrArg (fun position : WitnessCheckpoint.Cursor => position.2) exactRun.2.1
  exact Prod.ext (Prod.ext exactRun.1 cache) (Prod.ext exactRun.2.2 next)

attribute [local irreducible] serialize7Output serialize7After bodyOperations in
theorem body_run (offset : Nat) :
    MultiBlock.WitnessCircuit.body Preimage.privatePrograms [] offset =
      ((serialize7Output offset, (serialize7After offset).1),
       (bodyOperations offset, (serialize7After offset).2)) := by
  rw [CheckpointProgram.source_body]
  have run := run_of_checked _ (beginCursor offset) _ _ _ (bodyChecked offset)
  dsimp only [beginCursor] at run
  exact run

theorem synthesize_operations (offset : Nat) :
    (MultiBlock.WitnessCircuit.synthesize Preimage.privatePrograms).operations offset =
      bodyOperations offset := by
  rw [Preimage.synthesize_operations]
  change (MultiBlock.WitnessCircuit.body Preimage.privatePrograms [] offset).2.1 = _
  rw [body_run]

theorem synthesize_observe (offset : Nat) :
    SimpleShapes.observe ((MultiBlock.WitnessCircuit.synthesize Preimage.privatePrograms).operations
      offset) = bodyShapes := by
  rw [synthesize_operations, bodyShapes_eq]

theorem regionCount_observe (ops : Operations F) :
    ops.regionCount = (SimpleShapes.observe ops).length := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    cases op <;> simp only [Operations.regionCount, SimpleShapes.observe, List.length_cons, ih] <;>
      omega

/-- 1,932 regions at every offset. -/
theorem synthesize_regions (offset : Nat) :
    ((MultiBlock.WitnessCircuit.synthesize Preimage.privatePrograms).operations offset).regionCount =
      1932 := by
  rw [regionCount_observe, synthesize_observe]
  decide +kernel

set_option maxRecDepth 100000 in
theorem planned_rows : V1.slottedSummaryEndFrom bodyShapes (SimpleShapes.starts bodyShapes) = 5745 := by
  decide +kernel

end Midnight.SHA256.MultiBlock.Placement
