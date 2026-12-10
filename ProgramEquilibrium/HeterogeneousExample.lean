module

public import ProgramEquilibrium.Exposure
public import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FinCases

/-! # A three-player example with unequal call budgets

With row budgets (1/16, 1/2, 1/2), splitting calls between two peers gives a larger
least exposure than any routing that assigns at most one successor per row.
-/

public section
namespace ProgramEquilibrium.Routing

open Finset
namespace WeakCaller

/-- Row budgets for the weak caller and its two peers. -/
def budget (x : Fin 3) : ℚ := if x = 0 then 1/16 else 1/2

private def realizesBudget (w : Fin 3 → Fin 3 → ℚ) : Prop :=
  (∀ x j, 0 ≤ w x j) ∧ ∀ x, ∑ j, w x j ≤ budget x

private noncomputable def realize (w : Fin 3 → Fin 3 → ℚ) (hw : realizesBudget w) :
    Routing (Fin 3) (1/2) where
  weight x j := w x j
  nonneg x j := by exact_mod_cast hw.1 x j
  row_le x := by
    have h : budget x ≤ 1/2 := by unfold budget; split <;> norm_num
    have h' : (↑(∑ j, w x j) : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by
      exact_mod_cast (hw.2 x).trans h
    simpa using h'
  positive := by norm_num
  lt_one := by norm_num

/-- A candidate rational first-hit matrix is checked column by column before summing it. -/
private theorem certify (w h : Fin 3 → Fin 3 → ℚ) (hw : realizesBudget w)
    (hh : ∀ x i, h x i = if x = i then 1 else ∑ j, w x j * h j i) (i : Fin 3) :
    (realize w hw).exposure i = (↑(∑ x ∈ univ.erase i, h x i) : ℝ) := by
  have hc := (realize w hw).first_hit_unique i (fun x ↦ (h x i : ℝ)) (by
    funext x
    simp only [hitStep, realize]
    split_ifs with he
    · exact_mod_cast (by simpa [he] using (hh x i).symm : 1 = h x i)
    · exact_mod_cast (by simpa [he] using (hh x i).symm : ∑ j, w x j * h j i = h x i))
  simp only [exposure, ← hc, Rat.cast_sum]

private def splitWeight (x j : Fin 3) : ℚ := if x ≠ 0 ∧ x ≠ j then 1/4 else 0

private def splitHit (x i : Fin 3) : ℚ :=
  if x = i then 1 else if x = 0 then 0 else if i = 0 then 1/3 else 1/4

private theorem split_feasible : realizesBudget splitWeight := by
  unfold realizesBudget
  decide +kernel

/-- The weak caller stops. Each other player spends one quarter on each of its peers. -/
noncomputable def splitRouting : Routing (Fin 3) (1/2) := realize splitWeight split_feasible

/-- The three exposures for split routing are exactly (2/3, 1/4, 1/4). -/
theorem split_exposure (i : Fin 3) :
    splitRouting.exposure i = if i = 0 then 2/3 else 1/4 := by
  have hh : ∀ x i, splitHit x i = if x = i then 1 else ∑ j, splitWeight x j * splitHit j i := by
    decide +kernel
  have he : ∀ i : Fin 3, ∑ x ∈ univ.erase i, splitHit x i = if i = 0 then 2/3 else 1/4 := by
    decide +kernel
  rw [splitRouting, certify _ _ _ hh, he]
  split <;> norm_num

/-- The witness uses no loops and respects all three individual row budgets. -/
theorem split_weight (x j : Fin 3) :
    splitRouting.weight x j = if x ≠ 0 ∧ x ≠ j then 1/4 else 0 := by
  by_cases h : x ≠ 0 ∧ x ≠ j <;> simp [splitRouting, realize, splitWeight, h]

/-- Each witness row obeys the individual call budget. -/
theorem split_budget (x : Fin 3) : ∑ j, splitRouting.weight x j ≤ (budget x : ℝ) := by
  change ∑ j, (splitWeight x j : ℝ) ≤ _
  exact_mod_cast split_feasible.2 x

private def fullWeight (f : Fin 3 → Fin 3) (x j : Fin 3) : ℚ :=
  if j = f x then budget x else 0

private theorem full_feasible (f : Fin 3 → Fin 3) : realizesBudget (fullWeight f) := by
  constructor
  · intro x j
    simp only [fullWeight, budget]
    split_ifs <;> norm_num
  · intro x
    simp [fullWeight]

private def fullHit (f : Fin 3 → Fin 3) (x i : Fin 3) : ℚ :=
  if x = i then 1 else if f x = i then budget x else
    if f (f x) = i then budget x * budget (f x) else 0

private def successors (a b c x : Fin 3) := if x = 0 then a else if x = 1 then b else c

private theorem successors_eta (f : Fin 3 → Fin 3) : successors (f 0) (f 1) (f 2) = f := by
  funext x
  fin_cases x <;> rfl

private theorem full_hit_equations (f : Fin 3 → Fin 3) :
    ∀ x i, fullHit f x i = if x = i then 1 else ∑ j, fullWeight f x j * fullHit f j i := by
  have check : ∀ a b c x i, fullHit (successors a b c) x i =
      if x = i then 1 else
        ∑ j, fullWeight (successors a b c) x j * fullHit (successors a b c) j i := by
    decide +kernel
  simpa only [successors_eta] using check (f 0) (f 1) (f 2)

/-- At most one successor per row bounds the least exposure by 3/32, even with slack. -/
theorem single_successor_bound (Q : Routing (Fin 3) (1/2))
    (hb : ∀ x, ∑ j, Q.weight x j ≤ (budget x : ℝ)) (f : Fin 3 → Fin 3)
    (hf : ∀ x j, j ≠ f x → Q.weight x j = 0) : ∃ i, Q.exposure i ≤ 3/32 := by
  let S := realize (fullWeight f) (full_feasible f)
  have hdom (x j) : Q.weight x j ≤ S.weight x j := by
    by_cases hj : j = f x
    · calc
        _ ≤ ∑ k, Q.weight x k := single_le_sum (fun k _ ↦ Q.nonneg x k) (mem_univ j)
        _ ≤ (budget x : ℝ) := hb x
        _ = _ := by simp [S, realize, fullWeight, hj]
    · simp [S, realize, fullWeight, hj, hf x j hj]
  have bound : ∀ a b c, ∃ i, ∑ x ∈ univ.erase i, fullHit (successors a b c) x i ≤ 3/32 := by
    decide +kernel
  obtain ⟨i, hi⟩ := bound (f 0) (f 1) (f 2)
  rw [successors_eta] at hi
  refine ⟨i, (sum_le_sum (s := univ.erase i) fun x _ ↦ S.first_hit_mono Q hdom x i).trans ?_⟩
  change S.exposure i ≤ _
  rw [show S.exposure i = _ from certify _ _ _ (full_hit_equations f) i]
  have : (↑(∑ x ∈ univ.erase i, fullHit f x i) : ℝ) ≤ ((3/32 : ℚ) : ℝ) := by
    exact_mod_cast hi
  simpa using this

/-- One full-budget orientation of the triangle attains the single-successor price. -/
theorem single_successor_attains :
    ∃ (Q : Routing (Fin 3) (1/2)) (f : Fin 3 → Fin 3),
      (∀ x, f x ≠ x) ∧ (∀ x, ∑ j, Q.weight x j ≤ (budget x : ℝ)) ∧
      (∀ x j, j ≠ f x → Q.weight x j = 0) ∧ ∀ i, 3/32 ≤ Q.exposure i := by
  let f := successors 1 2 0
  let hw := full_feasible f
  refine ⟨realize (fullWeight f) hw, f, ?_, ?_, ?_, fun i ↦ ?_⟩
  · decide +kernel
  · intro x
    change ∑ j, (fullWeight f x j : ℝ) ≤ _
    exact_mod_cast hw.2 x
  · intro x j hj
    simp [realize, fullWeight, hj]
  · rw [certify _ _ _ (full_hit_equations f)]
    have h : ∀ k, 3/32 ≤ ∑ x ∈ univ.erase k, fullHit (successors 1 2 0) x k := by
      decide +kernel
    have : ((3/32 : ℚ) : ℝ) ≤ (↑(∑ x ∈ univ.erase i, fullHit f x i) : ℝ) := by
      exact_mod_cast h i
    simpa using this

end WeakCaller
end ProgramEquilibrium.Routing
