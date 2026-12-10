module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.Linarith

/-!
# First hits of a killed finite Markov chain

`Routing.firstHit` is the limit of finite-horizon hitting probabilities. A query row can
spend less than its budget, with the missing probability stopping the walk.
-/

@[expose] public section
namespace ProgramEquilibrium

variable (V : Type*) [Fintype V]

/-- Nonnegative call probabilities with a common row budget strictly between zero and one. -/
structure Routing (p : ℝ) where
  weight : V → V → ℝ
  nonneg : ∀ i j, 0 ≤ weight i j
  row_le : ∀ i, ∑ j, weight i j ≤ p
  positive : 0 < p
  lt_one : p < 1

namespace Routing

variable {V} [DecidableEq V] {p : ℝ} (Q : Routing V p)

/-- One more observation in a finite-horizon first-hit calculation. -/
noncomputable def hitStep (target : V) (h : V → ℝ) (i : V) : ℝ :=
  if i = target then 1 else ∑ j, Q.weight i j * h j

theorem hit_step_contracting (target : V) :
    ContractingWith ⟨p, Q.positive.le⟩ (Q.hitStep target) := by
  refine ⟨Q.lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  apply (dist_pi_le_iff (mul_nonneg Q.positive.le dist_nonneg)).2
  intro i
  by_cases hi : i = target
  · simp [hitStep, hi, mul_nonneg Q.positive.le dist_nonneg]
  rw [Real.dist_eq, hitStep, hitStep, ite_eq_right hi, ite_eq_right hi, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ j, |Q.weight i j * (x j - y j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, Q.weight i j * dist x y := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (Q.nonneg i j)]
      exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y j) (Q.nonneg i j)
    _ ≤ p * dist x y := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Q.row_le i) dist_nonneg

/-- Probability of hitting the target before stopping, with the initial vertex observed. -/
noncomputable def firstHit (i target : V) : ℝ :=
  (Q.hit_step_contracting target).fixedPoint (Q.hitStep target) i

/-- The finite-horizon calculation from zero converges to the first-hit column. -/
theorem tendsto_hit_step_iterate (target : V) :
    Filter.Tendsto (fun t : ℕ ↦ (Q.hitStep target)^[t] 0) Filter.atTop
      (nhds (fun i ↦ Q.firstHit i target)) :=
  (Q.hit_step_contracting target).tendsto_iterate_fixedPoint 0

/-- The first-hit equations determine each column uniquely. -/
theorem first_hit_unique (target : V) (h : V → ℝ) (hh : Q.hitStep target h = h) :
    h = fun i ↦ Q.firstHit i target :=
  (Q.hit_step_contracting target).fixedPoint_unique hh

theorem first_hit_eq (i target : V) :
    Q.firstHit i target =
      if i = target then 1 else ∑ j, Q.weight i j * Q.firstHit j target :=
  (congrFun (Q.hit_step_contracting target).fixedPoint_isFixedPt.eq i).symm

@[simp] theorem first_hit_self (i : V) : Q.firstHit i i = 1 := by
  rw [Q.first_hit_eq, ite_eq_left rfl]

theorem first_hit_of_ne {i target : V} (h : i ≠ target) :
    Q.firstHit i target = ∑ j, Q.weight i j * Q.firstHit j target := by
  rw [Q.first_hit_eq, ite_eq_right h]

private theorem hitStep_iterate_mem (i : V) (t : ℕ) (x : V) :
    (Q.hitStep i)^[t] 0 x ∈ Set.Icc (0 : ℝ) 1 := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', hitStep]
    split_ifs
    · simp
    · refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (Q.nonneg x j) (ih j).1, ?_⟩
      calc
        _ ≤ ∑ j, Q.weight x j * 1 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j).2 (Q.nonneg x j)
        _ ≤ 1 := by simpa using (Q.row_le x).trans Q.lt_one.le

/-- Each first-hit probability lies in the closed unit interval. -/
theorem first_hit_mem (x i : V) : Q.firstHit x i ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_pi_nhds.mp (Q.tendsto_hit_step_iterate i) x)
    (Filter.Eventually.of_forall fun t ↦ Q.hitStep_iterate_mem i t x)

/-- Thinning the call probabilities decreases each first-hit probability. -/
theorem first_hit_mono (R : Routing V p) (h : ∀ x j, R.weight x j ≤ Q.weight x j) (x i : V) :
    R.firstHit x i ≤ Q.firstHit x i := by
  apply le_of_tendsto_of_tendsto' (tendsto_pi_nhds.mp (R.tendsto_hit_step_iterate i) x)
    (tendsto_pi_nhds.mp (Q.tendsto_hit_step_iterate i) x)
  intro t
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply', hitStep]
    split_ifs
    · rfl
    · exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul (h x j) (ih j) (R.hitStep_iterate_mem i t j).1 (Q.nonneg x j)

end Routing
end ProgramEquilibrium
