module

public import ProgramEquilibrium.Continuation
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Simultaneous returns from independent root executions

At a common finite horizon take the product measure on root configurations. For any
specified set of players the eventual probability of seeing all their prescribed answers
factors into the individual return masses, including for profiles with divergence.
-/

@[expose] public section
namespace ProgramEquilibrium

open Finset MeasureTheory
open scoped ENNReal

variable {n : ℕ} {G : Network n}

local instance : MeasurableSpace (Config n) := ⊤

/-- Cylinder probability for independently executed roots at the same finite horizon. -/
noncomputable def jointAtTime (P : Profile G) (s : Finset (Fin n)) (a : Fin n → Bool) (t : ℕ) :
    ℝ≥0∞ :=
  Measure.pi (fun i ↦ (atTime P (enter i []) t).toMeasure)
    ((s : Set (Fin n)).pi fun i ↦ {Config.done (a i)})

theorem joint_at_time_eq_prod (P : Profile G) (s : Finset (Fin n)) (a : Fin n → Bool) (t : ℕ) :
    jointAtTime P s a t = ∏ i ∈ s, atTime P (enter i []) t (.done (a i)) := by
  rw [jointAtTime, Measure.pi_pi_finset]
  exact prod_congr rfl fun i _ ↦ PMF.toMeasure_apply_singleton _ _ trivial

/-- Eventual joint return mass. A finite collection of returns has a common finite horizon. -/
noncomputable def jointMass (P : Profile G) (s : Finset (Fin n)) (a : Fin n → Bool) :=
  ⨆ t, jointAtTime P s a t

/-- Independent-root product law from the finite common-horizon experiment. -/
theorem joint_mass_eq_prod (P : Profile G) (s : Finset (Fin n)) (a : Fin n → Bool) :
    jointMass P s a = ∏ i ∈ s, mass P i (a i) := by
  simp only [jointMass, joint_at_time_eq_prod]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    rw [← ih, ← result_mass_enter, resultMass, ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    apply le_antisymm
    · exact iSup_le fun t ↦ le_iSup_of_le t (le_iSup_of_le t le_rfl)
    · refine iSup_le fun t ↦ iSup_le fun u ↦ le_iSup_of_le (max t u) ?_
      apply mul_le_mul'
      · exact at_time_mono P _ _ (le_max_left ..)
      · exact prod_le_prod fun j _ ↦ at_time_mono P _ _ (le_max_right ..)

end ProgramEquilibrium
