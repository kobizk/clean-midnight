import Midnight.SHA256.MultiBlock.Chaining
import Midnight.SHA256.Semantics.Schedule
import Midnight.SHA256.Semantics.Rounds

/-! One block from any chaining state: the schedule, the 64 rounds and `CompressionState::add`
compute Clean's `compressBlock`. -/
namespace Midnight.SHA256.MultiBlock.Compress
open Halo2 hiding Cell
open Midnight.SHA256 Midnight.SHA256.WitnessCircuit WitnessBuild
open Semantics Semantics.Initialize Semantics.RoundGadgets Semantics.PrepareCircuit

attribute [local irreducible] WitnessCircuit.messageSchedule Rounds.source
  MultiBlock.WitnessCircuit.addStatesFull

theorem source_compress (state : Compression) (block : Array Cell) :
    MultiBlock.WitnessCircuit.compress state block = (do
      let words ← WitnessCircuit.messageSchedule block
      let final ← Rounds.source words state
      MultiBlock.WitnessCircuit.addStatesFull state final) := by
  unfold MultiBlock.WitnessCircuit.compress Rounds.source
  simp only [WitnessBuild.bind_assoc, WitnessBuild.pure_bind]

theorem compress_lawful (state : Compression) (block : Array Cell) :
    Lawful (MultiBlock.WitnessCircuit.compress state block) := by
  rw [source_compress]
  exact lawful_bind (Schedule.messageSchedule_lawful block) fun words =>
    lawful_bind (Rounds.source_lawful words state) fun final =>
      Chaining.addStatesFull_lawful state final

theorem compressBlock_eq (state : Vector Nat 8) (block : Vector Nat 16) :
    Feedforward.expected state
      (Specs.SHA256.sha256Compress state (Specs.SHA256.messageSchedule block)) =
      Specs.SHA256.compressBlock state block := rfl

/-- Block words are given by value and bound, as `blockFromBytes` delivers them. -/
theorem compress_sound (env : Placed Environment F) (table : Gates.SpreadTable env.env)
    (state : Compression) (h : Vector Nat 8) (rep : StateRep env state h)
    (block : Array Cell) (words : Vector Nat 16)
    (values : block.map (cellValue env.place env.env) = words.toArray)
    (bounded : ∀ cell ∈ block, cellValue env.place env.env cell < 2 ^ 32) :
    Sound env (MultiBlock.WitnessCircuit.compress state block)
      (fun next => StateRep env next (Specs.SHA256.compressBlock h words)) := by
  rw [source_compress]
  apply sound_bind (Schedule.messageSchedule_lawful block)
    (Schedule.messageSchedule_sound env table block words values bounded)
  intro schedule scheduled
  have scheduleRep := Rounds.ScheduleRep.of_values env schedule
    (Specs.SHA256.messageSchedule words) scheduled.1 scheduled.2
  apply sound_bind (Rounds.source_lawful schedule state)
    (Rounds.source_sound env table schedule _ scheduleRep state h rep)
  intro final finalRep
  rw [← compressBlock_eq]
  exact Chaining.addStatesFull_sound table rep finalRep

theorem compress_complete (env : Placed ProverEnvironment F)
    (table : Gates.SpreadTable env.env.toEnvironment)
    (state : Compression) (h : Vector Nat 8) (rep : StateRep env.toEnvironment state h)
    (block : Array Cell) (words : Vector Nat 16)
    (values : block.map (cellValue env.place env.env.toEnvironment) = words.toArray)
    (bounded : ∀ cell ∈ block, cellValue env.place env.env.toEnvironment cell < 2 ^ 32) :
    Complete env (MultiBlock.WitnessCircuit.compress state block)
      (fun next => StateRep env.toEnvironment next (Specs.SHA256.compressBlock h words)) := by
  rw [source_compress]
  apply complete_bind (Schedule.messageSchedule_lawful block)
    (Schedule.messageSchedule_complete env table block words values bounded)
  intro schedule scheduled
  have scheduleRep := Rounds.ScheduleRep.of_values env.toEnvironment schedule
    (Specs.SHA256.messageSchedule words) scheduled.1 scheduled.2
  have rounds : Complete env (Rounds.source schedule state) (fun final =>
      StateRep env.toEnvironment final
        (Specs.SHA256.sha256Compress h (Specs.SHA256.messageSchedule words))) :=
    fun cache self valid witnesses =>
      Rounds.source_complete env table schedule _ scheduleRep state h rep cache self valid witnesses
  apply complete_bind (Rounds.source_lawful schedule state) rounds
  intro final finalRep
  rw [← compressBlock_eq]
  exact Chaining.addStatesFull_complete table rep finalRep

end Midnight.SHA256.MultiBlock.Compress
