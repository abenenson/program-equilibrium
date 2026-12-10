module

public import ProgramEquilibrium.Continuation
public import ProgramEquilibrium.Game

/-! # Stopping a program execution at its first entry to a player -/

@[expose] public section
namespace ProgramEquilibrium
open scoped ENNReal
variable {n : ℕ} {G : Network n}

/-- Backward update for the stopped execution. Entry into the target pays one immediately;
a root return before that entry pays zero. -/
noncomputable def entryStep (P : Profile G) (i : Fin n) (f : Config n → ℝ≥0∞) :
    Config n → ℝ≥0∞
  | .done _ => 0
  | .running x s st => if x = i then 1 else avg (step P (.running x s st)) f

/-- Probability of entering the target among the first t configurations of the execution. -/
noncomputable def entryBy (P : Profile G) (i : Fin n) : ℕ → Config n → ℝ≥0∞
  | 0 => fun _ ↦ 0
  | t+1 => entryStep P i (entryBy P i t)

/-- Eventual probability of reaching the target, before reading its code. -/
noncomputable def entryProb (P : Profile G) (i : Fin n) (c : Config n) : ℝ≥0∞ :=
  ⨆ t, entryBy P i t c

theorem entry_by_mono (P : Profile G) (i : Fin n) (c : Config n) :
    Monotone fun t ↦ entryBy P i t c := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing c with
  | zero => exact zero_le
  | succ t ih =>
    cases c with
    | done => rfl
    | running x s st =>
      simp only [entryBy, entryStep]
      split_ifs
      · rfl
      · exact avg_mono _ ih

theorem entry_by_le_one (P : Profile G) (i : Fin n) (t : ℕ) (c : Config n) :
    entryBy P i t c ≤ 1 := by
  induction t generalizing c with
  | zero => exact zero_le
  | succ t ih =>
    cases c with
    | done => exact zero_le
    | running x s st =>
      simp only [entryBy, entryStep]
      split_ifs
      · rfl
      · exact (avg_mono _ ih).trans (avg_const _ 1).le

theorem entry_prob_le_one (P : Profile G) (i : Fin n) (c : Config n) : entryProb P i c ≤ 1 :=
  iSup_le fun t ↦ entry_by_le_one P i t c

theorem entry_prob_step (P : Profile G) (i : Fin n) (c : Config n) :
    entryProb P i c = entryStep P i (entryProb P i) c := by
  unfold entryProb
  rw [← (entry_by_mono P i c).iSup_nat_add 1]
  cases c with
  | done => simp [entryBy, entryStep]
  | running x s st =>
    simp only [entryBy, entryStep]
    split_ifs
    · simp
    · exact (avg_i_sup _ _ (entry_by_mono P i)).symm

/-- Code substitution at the stopped vertex leaves every first-entry probability invariant. -/
theorem entry_prob_replace (P : Profile G) (i : Fin n) (d : Program G i) (c : Config n) :
    entryProb (replace P i d) i c = entryProb P i c := by
  unfold entryProb
  congr 1
  funext t
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    cases c with
    | done => rfl
    | running x s st =>
      simp only [entryBy, entryStep]
      split_ifs with hx
      · rfl
      · rw [funext ih]
        simp [step, replace, hx]

/-- Any reduction in return mass under substitution requires entering the replaced player. -/
theorem result_mass_le_replace_add_entry (P : Profile G) (i : Fin n) (d : Program G i)
    (c : Config n) (a : Bool) :
    resultMass P c a ≤ resultMass (replace P i d) c a + entryProb P i c := by
  apply iSup_le
  intro t
  induction t generalizing c with
  | zero =>
    cases c with
    | done b => simp [PMF.pure_apply]
    | running => simp [PMF.pure_apply]
  | succ t ih =>
    cases c with
    | done b => simp [PMF.pure_apply]
    | running x s st =>
      rw [entry_prob_step]
      by_cases hx : x = i
      · simp only [entryStep, ite_eq_left hx]
        exact (PMF.coe_le_one _ _).trans (le_add_self)
      · rw [entryStep, ite_eq_right hx, result_mass_step, at_time_first]
        simp only [step, replace, Function.update_of_ne hx, PMF.bind_apply]
        exact (avg_mono _ ih).trans_eq (avg_add ..)

/-- A stopped subcall can enter the target itself, or return an answer and let the
resumed caller enter it. The continuation bound need only cover the given horizon. -/
theorem entry_by_graft_le (P : Profile G) (i : Fin n) (outer : List (Frame n))
    (w : Bool → ℝ≥0∞) (t : ℕ) (hw : ∀ b, entryBy P i t (resumeCallers outer (.done b)) ≤ w b)
    (c : Config n) : entryBy P i t (graft outer c) ≤ entryProb P i c + returned P c w := by
  induction t generalizing c with
  | zero => exact zero_le
  | succ t ih =>
    cases c with
    | done b => exact (hw b).trans (by rw [returned_done]; exact le_add_self)
    | running x s st =>
      rw [entry_prob_step]
      by_cases hx : x = i
      · simp [entryBy, entryStep, graft, resumeCallers, withCallers, hx]
      · simp only [entryBy, graft, resumeCallers, withCallers, entryStep, ite_eq_right hx]
        rw [show step P (.running x s (st ++ outer)) = _ from step_graft P outer st x s, avg_map,
          returned_step P (.running x s st), ← avg_add]
        exact avg_mono _ (ih fun b ↦
          (entry_by_mono P i _ (Nat.le_succ t)).trans (hw b))

/-- First entry before the marked invocation returns to its caller. The stopped observer
intercepts that return and discards the remainder of the outer execution. -/
noncomputable def subEntryBy (P : Profile G) (i : Fin n) (depth : ℕ) :
    ℕ → Config n → ℝ≥0∞
  | 0, _ => 0
  | _ + 1, .done _ => 0
  | t + 1, .running x s st => if x = i then 1 else
      avg (observedStep P depth (.running x s st)) (subEntryBy P i depth t)

/-- Grafting a suspended caller preserves the finite-horizon entry law within the subtree. -/
theorem sub_entry_by_with_callers (P : Profile G) (i : Fin n) (outer : List (Frame n))
    (t : ℕ) (c : Config n) :
    subEntryBy P i outer.length t (withCallers outer c) = entryBy P i t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    cases c with
    | done => rfl
    | running x s st =>
      simp only [withCallers, subEntryBy, entryBy, entryStep]
      split_ifs
      · rfl
      · rw [show observedStep P outer.length (.running x s (st ++ outer)) = _ from
          observed_step_with_callers P outer (.running x s st), avg_map]
        simp only [ih]

end ProgramEquilibrium
