module

public import ProgramEquilibrium.CopyCycle

/-! # Rigidity of the local distributions at full copy exposure -/

@[expose] public section
namespace ProgramEquilibrium

open scoped ENNReal
variable {n : ℕ} {G : Network n} {p : ℝ}

/-- A positive effective call weight witnesses an allowed edge. -/
theorem allowed_of_copy_weight_pos (S : Policies G) {x j : Fin n} (h : 0 < copyWeight S x j) :
    G x j := by
  by_contra hn
  have hz (z : Plan G x) : z.falseNeighbor ≠ some j := by
    cases z with
    | stop a => simp [Plan.falseNeighbor]
    | ask k hk r =>
      have hkj : k ≠ j := fun e ↦ hn (e ▸ hk)
      cases hr : r false <;> simp [Plan.falseNeighbor, hr, hkj]
  simp [copyWeight, planMean, hz] at h

/-- Full cooperation identifies each effective call with its single copy-plan atom. -/
theorem copy_weight_eq_copy_atom (S : Policies G) (hc : Cooperates (install S)) {x j : Fin n}
    (hE : G x j) : copyWeight S x j = (S x (.ask j hE id)).toReal := by
  classical
  unfold copyWeight planMean
  rw [Finset.sum_eq_single (.ask j hE id)]
  · simp [Plan.falseNeighbor]
  · intro z _ hz
    by_cases hw : S x z = 0
    · simp [hw]
    have ha := on_contribution_of_pos S hc z hw
    suffices z.falseNeighbor ≠ some j by simp [this]
    cases z with
    | stop a => simp [Plan.falseNeighbor]
    | ask k hk r =>
      change r true = true at ha
      cases hf : r false
      · have hr : r = id := by funext b; cases b <;> assumption
        subst r
        intro e
        exact hz (by have : k = j := Option.some.inj e; subst k; rfl)
      · simp [Plan.falseNeighbor, hf]
  · simp

private theorem stop_add_route (S : Policies G) (hc : Cooperates (install S)) (x : Fin n) :
    (S x (.stop true)).toReal + ∑ j, (route S x j).toReal = 1 := by
  classical
  have h : planMean S x (fun z ↦ (if z = .stop true then 1 else 0) +
      Plan.forward (fun _ ↦ 1) z) = planMean S x (fun _ ↦ 1) := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases hw : S x z = 0
    · simp [hw]
    have ha := on_contribution_of_pos S hc z hw
    cases z with
    | stop b => change b = true at ha; simp [ha, Plan.forward, Plan.neighbor]
    | ask j _ r => simp [Plan.forward, Plan.neighbor]
  rw [plan_mean_const] at h
  have hf := plan_mean_forward S x (fun _ ↦ 1)
  simp only [mul_one] at hf
  rw [← hf]
  simpa [planMean, mul_add, mul_ite, Finset.sum_add_distrib] using h

/-- Saturation at the successor pins down both atoms of each local PMF and exhausts its mass. -/
theorem eq_copy_cycle_of_full_weight (S : Policies G) (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (hc : Cooperates (install S)) (σ : Equiv.Perm (Fin n))
    (hE : ∀ x, G x (σ x)) (hfull : ∀ x, copyWeight S x (σ x) = p) :
    S = copyCycle p hp'.le σ hE := by
  classical
  let C := copyCycle p hp'.le σ hE
  funext x
  have hcall := (copy_weight_eq_copy_atom S hc (hE x)).symm.trans (hfull x)
  have hrow := (routing S hp hp' hs).row_le x
  change ∑ j, (route S x j).toReal ≤ (p : ℝ) at hrow
  have hstop := stop_add_route S hc x
  have hle (z : Plan G x) : (C x z).toReal ≤ (S x z).toReal := by
    change (copyCycle p hp'.le σ hE x z).toReal ≤ _
    rw [copy_cycle_apply hp']
    by_cases hz : z = .stop true
    · subst z
      simp only [reduceCtorEq, ↓reduceIte, add_zero]
      rw [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr (by exact_mod_cast hp'.le))
        ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofReal (by exact_mod_cast hp.le)]
      linarith
    by_cases ha : z = .ask (σ x) (hE x) id
    · subst z
      simp [hcall, ENNReal.toReal_ofReal (by exact_mod_cast hp.le : 0 ≤ (p : ℝ))]
    · simp [hz, ha]
  have he : ∑ z, (C x z).toReal = ∑ z, (S x z).toReal := by
    simpa [planMean] using (plan_mean_const C x 1).trans (plan_mean_const S x 1).symm
  apply PMF.ext
  intro z
  apply (ENNReal.toReal_eq_toReal_iff' ((S x).apply_ne_top z) ((C x).apply_ne_top z)).mp
  exact ((Finset.sum_eq_sum_iff_of_le fun w _ ↦ hle w).mp he z (Finset.mem_univ _)).symm

end ProgramEquilibrium
