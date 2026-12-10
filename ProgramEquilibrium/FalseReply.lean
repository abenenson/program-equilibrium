module

public import ProgramEquilibrium.HonestReturn

/-! # Propagation of defection through the reply functions of a cooperating profile -/

@[expose] public section
namespace ProgramEquilibrium

open scoped ENNReal
variable {n : ℕ} {G : Network n} {x : Fin n}

/-- Action returned when the callee contributes. -/
def Plan.onContribution : Plan G x → Bool
  | .stop a => a
  | .ask _ _ reply => reply true

/-- Neighbor whose false answer the plan passes back as false, when there is one. -/
def Plan.falseNeighbor : Plan G x → Option (Fin n)
  | .stop _ => none
  | .ask j _ reply => if reply false then none else some j

theorem Cooperates.prob_false {P : Profile G} (hc : Cooperates P) (i : Fin n) :
    (mass P i false).toReal = 0 := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (mass_add_le_one P i)
  rw [ENNReal.toReal_add (mass_ne_top P i false) (mass_ne_top P i true), hc i,
    ENNReal.toReal_one] at h
  linarith [ENNReal.toReal_nonneg (a := mass P i false)]

/-- Full cooperation forces a contributing response on every positive-mass plan. -/
theorem on_contribution_of_pos (S : Policies G) (hc : Cooperates (install S)) (z : Plan G x)
    (hz : S x z ≠ 0) : z.onContribution = true := by
  have h := prob_honest S (install S) (x := x) rfl false
  rw [hc.prob_false x, planMean] at h
  have he (w : Plan G x) :
      Plan.action (fun j b ↦ (mass (install S) j b).toReal) false w =
        if w.onContribution then 0 else 1 := by
    cases w with
    | stop b => cases b <;> rfl
    | ask j _ r =>
      cases hf : r false <;> cases ht : r true <;>
        simp [Plan.action, Plan.onContribution, hf, ht, hc j, hc.prob_false j]
  simp_rw [he] at h
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun w (_ : w ∈ Finset.univ) ↦
    mul_nonneg (ENNReal.toReal_nonneg (a := S x w))
      (show (0 : ℝ) ≤ (if w.onContribution then 0 else 1) by split <;> norm_num))).mp h.symm z
        (Finset.mem_univ _)
  cases hgood : z.onContribution
  · simp [hgood, (ENNReal.toReal_pos hz ((S x).apply_ne_top z)).ne'] at hterm
  · rfl

/-- Probability of calling a given neighbor and forwarding its defection. -/
noncomputable def copyWeight (S : Policies G) (x j : Fin n) : ℝ :=
  planMean S x (fun z ↦ if z.falseNeighbor = some j then 1 else 0)

theorem copy_weight_nonneg (S : Policies G) (x j : Fin n) : 0 ≤ copyWeight S x j := by
  unfold copyWeight planMean
  exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (by dsimp only; split <;> norm_num)

theorem copy_weight_le_route (S : Policies G) (x j : Fin n) :
    copyWeight S x j ≤ (route S x j).toReal := by
  have he := plan_mean_forward S x (fun k ↦ if k = j then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at he
  rw [← he, copyWeight, planMean, planMean]
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  cases z with
  | stop a => simp [Plan.falseNeighbor, Plan.forward, Plan.neighbor]
  | ask k _ r =>
    cases hf : r false <;> by_cases h : k = j <;>
      simp [Plan.falseNeighbor, Plan.forward, Plan.neighbor, hf, h]

/-- Keep precisely the call mass that transmits a defection. -/
noncomputable def copyRouting (S : Policies G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) : Routing (Fin n) (p : ℝ) where
  weight := copyWeight S
  nonneg := copy_weight_nonneg S
  row_le x := (Finset.sum_le_sum fun j _ ↦ copy_weight_le_route S x j).trans
    ((routing S hp hp' hs).row_le x)
  positive := by exact_mod_cast hp
  lt_one := by exact_mod_cast hp'

theorem sum_copy_weight_mul (S : Policies G) (x : Fin n) (f : Fin n → ℝ) :
    ∑ j, copyWeight S x j * f j = planMean S x (fun z ↦ z.falseNeighbor.elim 0 f) := by
  simp only [copyWeight, planMean, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  cases h : z.falseNeighbor <;> simp [mul_ite, ite_mul]

/-- Under a replacement, an honest root can return false only by forwarding a false answer. -/
theorem prob_false_honest (S : Policies G) (hc : Cooperates (install S)) (P : Profile (OpenCalls n))
    (hx : P x = install S x) :
    (mass P x false).toReal = ∑ j, copyWeight S x j * (mass P j false).toReal := by
  rw [prob_honest S P hx, sum_copy_weight_mul, planMean, planMean]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : S x z = 0
  · simp [hz]
  have h := on_contribution_of_pos S hc z hz
  congr 1
  cases z with
  | stop a =>
    change a = true at h
    simp [Plan.action, Plan.falseNeighbor, h]
  | ask j _ r =>
    change r true = true at h
    cases hf : r false <;> simp [Plan.action, Plan.falseNeighbor, h, hf]

/-- Every root's defection probability is the replacement's own probability times its
first-hit probability in the routing restricted to false-forwarding calls. -/
theorem prob_false_replace_eq_first_hit (S : Policies G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (hc : Cooperates (install S)) (i : Fin n)
    (d : Program (OpenCalls n) i) (x : Fin n) :
    (mass (replace (install S) i d) x false).toReal =
      (copyRouting S hp hp' hs).firstHit x i * (mass (replace (install S) i d) i false).toReal := by
  let P := replace (install S) i d
  apply (copyRouting S hp hp' hs).eq_first_hit_mul i (fun j ↦ (mass P j false).toReal)
  intro j hj
  exact prob_false_honest S hc _ (Function.update_of_ne hj d (install S))

end ProgramEquilibrium
