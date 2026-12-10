module

public import ProgramEquilibrium.Results
public import ProgramEquilibrium.CycleRouting

/-! # Budget, return probability and incentives of a copy-cycle profile -/

@[expose] public section
namespace ProgramEquilibrium

open scoped ENNReal Classical
variable {n : ℕ} {G : Network n} {p : ℝ}

section Copy
variable (hp : 0 < p) (hp' : p < 1) (σ : Equiv.Perm (Fin n)) (hE : ∀ x, G x (σ x))

/-- The two atoms of the local policy, with their exact probabilities. -/
theorem copy_cycle_apply (i : Fin n) (z : Plan G i) :
    copyCycle p hp'.le σ hE i z =
      (if z = .stop true then 1 - ENNReal.ofReal p else 0) +
      (if z = .ask (σ i) (hE i) id then ENNReal.ofReal p else 0) := by
  classical
  rw [copyCycle, PMF.map_apply, tsum_fintype]
  simp [PMF.ofFintype_apply, add_comm]

include hp in
theorem plan_mean_copy_cycle (i : Fin n) (f : Plan G i → ℝ) :
    planMean (copyCycle p hp'.le σ hE) i f =
      (1 - (p : ℝ)) * f (.stop true) + p * f (.ask (σ i) (hE i) id) := by
  classical
  have hle : ENNReal.ofReal (p : ℝ) ≤ 1 := ENNReal.ofReal_le_one.mpr (by exact_mod_cast hp'.le)
  have he (z : Plan G i) : (copyCycle p hp'.le σ hE i z).toReal =
      (if z = .stop true then 1 - (p : ℝ) else 0) +
      (if z = .ask (σ i) (hE i) id then (p : ℝ) else 0) := by
    rw [copy_cycle_apply hp']
    split_ifs <;> simp [tsub_add_cancel_of_le hle, ENNReal.toReal_sub_of_le hle,
      ENNReal.toReal_ofReal (by exact_mod_cast hp.le : 0 ≤ (p : ℝ))]
  simp [planMean, he, add_mul, ite_mul, Finset.sum_add_distrib]

theorem route_copy_cycle (i j : Fin n) :
    route (copyCycle p hp'.le σ hE) i j = if j = σ i then ENNReal.ofReal p else 0 := by
  classical
  rw [route, copyCycle, PMF.map_comp, PMF.map_apply, tsum_fintype]
  simp [Plan.neighbor, PMF.ofFintype_apply]

theorem budget_copy_cycle : WithinBudget (copyCycle p hp'.le σ hE) p := by
  intro i
  simp only [route_copy_cycle hp' σ hE, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    le_refl]

include hp in
theorem copy_weight_copy_cycle (i j : Fin n) :
    copyWeight (copyCycle p hp'.le σ hE) i j = if j = σ i then (p : ℝ) else 0 := by
  rw [copyWeight, plan_mean_copy_cycle hp hp']
  simp [Plan.falseNeighbor, eq_comm]

end Copy

/-- Cooperation is itself a certificate of almost-sure termination. -/
theorem Cooperates.terminates {P : Profile G} (hc : Cooperates P) : Terminates P := by
  intro i
  apply (mass_add_le_one P i).antisymm
  simp [hc i]

/-- For a cooperating policy, every replacement is unprofitable precisely when each
player's false-forwarding exposure covers the cost-benefit ratio. -/
theorem nash_iff_exposure (S : Policies G) (hp : 0 < p) (hp' : p < 1) (hs : WithinBudget S p)
    (hc : Cooperates (install S)) {b c : ℝ} (hb : 0 < b) :
    Nash (install S) b c ↔ ∀ i, c / b ≤ (copyRouting S hp hp' hs).exposure i := by
  have hD := gain_defect S hp hp' hs hc b c
  constructor
  · intro h i
    have hn := sub_nonpos.mpr (h.2 i (defect _ i))
    change gain (install S) b c i _ ≤ 0 at hn
    rw [hD i] at hn
    exact (div_le_iff₀ hb).mpr (by linarith)
  · intro h
    refine ⟨hc.terminates, fun i d ↦ sub_nonpos.mp ?_⟩
    have he := ((marginal_reduction p hp hp' S hs hc b c hb i).2 d).1
    rw [hD i] at he
    exact he.trans (mul_nonpos_of_nonneg_of_nonpos (add_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg) (by have := (div_le_iff₀ hb).mp (h i); linarith))

/-- The stop probability makes the contribution equation have the unique solution one. -/
theorem cooperates_copy_cycle (hp : 0 < p) (hp' : p < 1) (σ : Equiv.Perm (Fin n))
    (hE : ∀ x, G x (σ x)) : Cooperates (install (copyCycle p hp'.le σ hE)) := by
  let S := copyCycle p hp'.le σ hE
  let f (x : Fin n) := (mass (install S) x true).toReal
  have hf (x : Fin n) : f x = 1 - p + p * f (σ x) := by
    change (mass (install S) x true).toReal = _
    rw [prob_honest S _ rfl true, plan_mean_copy_cycle hp hp']
    simp [Plan.action, f]
  intro i
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_min f
  have hm := mul_le_mul_of_nonneg_left (hj (σ j)) (by exact_mod_cast hp.le : 0 ≤ (p : ℝ))
  have hlt : 0 < 1 - (p : ℝ) := by exact_mod_cast sub_pos.mpr hp'
  have hmin : 1 ≤ f j := by
    by_contra! h
    nlinarith only [hf j, hm, mul_pos hlt (sub_pos.mpr h)]
  apply le_antisymm (le_trans (le_add_self (a := mass (install S) i true)
    (b := mass (install S) i false)) (mass_add_le_one _ _))
  exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top (mass_ne_top _ _ _)).mp
    (by simpa [f, S] using hmin.trans (hj i))

theorem spanning_cycle_iff (σ : Equiv.Perm (Fin n)) :
    SpanningCycle G σ ↔ (∀ x, G x (σ x)) ∧ σ.IsCycleOn Set.univ := by
  constructor
  · rintro ⟨hE, horb⟩
    refine ⟨hE, σ.bijective.bijOn_univ, fun x _ y _ ↦ ?_⟩
    obtain ⟨k, hk⟩ := horb x y
    exact ⟨k, by rw [zpow_natCast]; exact hk⟩
  · rintro ⟨hE, hcy⟩
    exact ⟨hE, fun x y ↦ (hcy.2 (Set.mem_univ x) (Set.mem_univ y)).exists_nat_pow_eq⟩

/-- The spanning copy cycle sustains cooperation up to and including the threshold. -/
theorem sustains_copy_cycle (hp : 0 < p) (hp' : p < 1) (σ : Equiv.Perm (Fin n))
    (hσ : SpanningCycle G σ) {b c : ℝ} (hb : 0 < b) (hc : c / b ≤ threshold n p) :
    Sustains (copyCycle p hp'.le σ hσ.1) p b c := by
  let S := copyCycle p hp'.le σ hσ.1
  have hs := budget_copy_cycle hp' σ hσ.1
  have hcoop := cooperates_copy_cycle hp hp' σ hσ.1
  let R := copyRouting S hp hp' hs
  have hr : R.OnCycle σ :=
    ⟨((spanning_cycle_iff σ).mp hσ).2, copy_weight_copy_cycle hp hp' σ hσ.1⟩
  refine ⟨hs, hcoop, (nash_iff_exposure S hp hp' hs hcoop hb).mpr fun i ↦ ?_⟩
  change c / b ≤ R.exposure i
  simpa [R.exposure_of_on_cycle hr, threshold] using hc

end ProgramEquilibrium
