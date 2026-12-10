module

public import ProgramEquilibrium.BenefitPrice
public import Mathlib.GroupTheory.Perm.Fin

/-! # Positive prices and pivotal single failures

A symmetric monotone benefit has price zero on every graph exactly when its top
increment vanishes. A spanning cycle with a pivotal predecessor sustains a positive price
irrespective of the benefit's other increments.
-/

@[expose] public section
namespace ProgramEquilibrium
open Finset
variable {n : ℕ} {G : Network n} {p : ℝ} {b c : ℝ}

private theorem le_countMean {xs : List ℝ} (hx : ∀ x ∈ xs, x ∈ Set.Icc 0 1)
    {l : ℕ → ℝ} (hl : Monotone l) (k : ℕ) : l k ≤ countMean xs l k := by
  apply (count_mean_bounds (b := l (k+xs.length)) hx ?_).1
  exact fun _ h h' ↦ ⟨hl h, hl h'⟩

/-- A zero top marginal gives exactly the nonpositive costs on each graph. -/
theorem exists_sustains_benefit_flat_iff (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b)
    {f : ℕ → ℝ} (hf : Monotone f) (hw : f (n-1) = f (n-2)) :
    (∃ S : Policies G, SustainsBenefit S otherVoters (benefitLoss (n-1) f) p b c) ↔ c ≤ 0 := by
  let l := benefitLoss (n-1) f
  have hz : l 0 = 0 := by simp [l, benefitLoss]
  have hw' : increment l 0 = 0 := by simp [increment, l, benefitLoss, hw,
    show n-1-1 = n-2 by omega]
  constructor
  · rintro ⟨S,h⟩
    have hi := h.cost_le_marginal hp hp' hb (benefit_loss_mono _ hf) hz ⟨0,by omega⟩
    rw [hw', zero_mul] at hi
    simpa using (div_le_iff₀ hb).mp hi
  · intro h
    refine ⟨_, stop_budget, stop_cooperates, fun i d ↦ ?_⟩
    exact (mul_nonpos_of_nonpos_of_nonneg h (missing_prob_mem _ _).1).trans (mul_nonneg hb.le
      (hz ▸ le_countMean (mapped_mem _ _) (benefit_loss_mono _ hf) 0))

/-- The predecessor on a spanning cycle alone guarantees loss w whenever it fails. -/
theorem sustains_benefit_pivotal_copy_cycle (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (hb : 0 < b) {σ : Equiv.Perm (Fin n)} (hσ : SpanningCycle G σ)
    {f : ℕ → ℝ} (hf : Monotone f) (ht : c/b ≤ (p:ℝ)*(f (n-1)-f (n-2))) :
    SustainsBenefit (copyCycle p hp'.le σ hσ.1) otherVoters (benefitLoss (n-1) f) p b c := by
  let S := copyCycle p hp'.le σ hσ.1
  have hs := budget_copy_cycle hp' σ hσ.1
  let R := copyRouting S hp hp' hs
  have hr : R.OnCycle σ := ⟨((spanning_cycle_iff σ).mp hσ).2, copy_weight_copy_cycle hp hp' σ hσ.1⟩
  apply (sustains_benefit_iff_thinning S hp hp' hs (cooperates_copy_cycle hp hp' σ hσ.1) hb
    (benefit_loss_mono _ hf)).mpr
  intro i s he
  let h := R.hitColumn i
  have hmem : (p:ℝ) ∈ h := by
    apply (R.hit_column_on_cycle hr i).mem_iff.mpr
    exact List.mem_map.mpr ⟨0,by simp [mem_toList]; omega, by simp⟩
  let ys := h.erase (p:ℝ)
  have hys : ∀ y ∈ ys.map (s*·), y ∈ Set.Icc 0 1 := by
    intro _ hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have him := R.hit_column_mem i x (List.mem_of_mem_erase hx)
    exact ⟨mul_nonneg he.1 him.1,(mul_le_of_le_one_left him.1 he.2).trans him.2⟩
  let l := benefitLoss (n-1) f
  have h₀ := le_countMean hys (benefit_loss_mono (n-1) hf) 0
  have h₁ := le_countMean hys (benefit_loss_mono (n-1) hf) 1
  change c/b*s ≤ countMean (h.map (s*·)) l 0
  rw [count_mean_perm ((List.perm_cons_erase hmem).map (s*·))]
  change c/b*s ≤ (1-s*p)*countMean (ys.map (s*·)) l 0 + s*p*countMean (ys.map (s*·)) l 1
  have hsp : s*(p:ℝ) ∈ Set.Icc 0 1 := ⟨mul_nonneg he.1 R.positive.le,
    (mul_le_of_le_one_left R.positive.le he.2).trans R.lt_one.le⟩
  change l 0 ≤ _ at h₀
  change l 1 ≤ _ at h₁
  have hz : l 0 = 0 := by simp [l, benefitLoss]
  have hw : l 1 = f (n-1) - f (n-2) := by simp [l, benefitLoss, show n-1-1 = n-2 by omega]
  rw [hz] at h₀
  nlinarith only [mul_le_mul_of_nonneg_right ht he.1,
    mul_le_mul_of_nonneg_left (hw ▸ h₁) hsp.1, mul_nonneg (sub_nonneg.mpr hsp.2) h₀]

/-- Universal zero price is equivalent to a zero top marginal, with graph quantification
outside the price statement. The complete graph supplies the positive-price witness. -/
theorem zero_on_every_graph_iff (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b)
    {f : ℕ → ℝ} (hf : Monotone f) :
    (∀ (G : Network n) (c : ℝ), (∃ S : Policies G,
      SustainsBenefit S otherVoters (benefitLoss (n-1) f) p b c) ↔ c ≤ 0) ↔
      f (n-1) = f (n-2) := by
  refine ⟨fun h ↦ ?_, fun hw _ _ ↦ exists_sustains_benefit_flat_iff hn hp hp' hb hf hw⟩
  by_contra hw
  have hpos := lt_of_le_of_ne (hf (by omega : n-2 ≤ n-1)) (Ne.symm hw)
  let c := b * ((p:ℝ)*(f (n-1)-f (n-2)))
  have hc : 0 < c := mul_pos hb (mul_pos (by exact_mod_cast hp) (sub_pos.mpr hpos))
  have hσ : SpanningCycle (OpenCalls n) (finRotate n) := by
    apply (spanning_cycle_iff _).mpr
    refine ⟨fun _ ↦ trivial, ?_⟩
    simpa only [← Equiv.Perm.coe_support_eq_set_support, support_finRotate_of_le hn,
      coe_univ] using (isCycle_finRotate_of_le hn).isCycleOn
  exact hc.not_ge ((h _ c).mp ⟨_,sustains_benefit_pivotal_copy_cycle hn hp hp' hb hσ hf
    (by simp [c, hb.ne'])⟩)

/-- For a submodular benefit with positive top marginal w the sharp ceiling is wT,
equality forces the full copy-cycle policy, and the additive uniform gap scales by w. -/
theorem submodular_price (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    {f : ℕ → ℝ} (hf : Monotone f) (hconc : AntitoneOn (increment f) (Set.Iio (n-1)))
    {w : ℝ} (hw : w = f (n-1)-f (n-2)) (hwpos : 0 < w) :
    (∀ (S : Policies G) b c, 0 < b →
        SustainsBenefit S otherVoters (benefitLoss (n-1) f) p b c → c/b ≤ w * threshold n p) ∧
    (∀ b c, 0 < b → c/b = w * threshold n p → ∀ (S : Policies G),
        SustainsBenefit S otherVoters (benefitLoss (n-1) f) p b c ↔
      ∃ σ, ∃ hσ : SpanningCycle G σ, S = copyCycle p hp'.le σ hσ.1) ∧
    (∀ σ (hσ : SpanningCycle G σ) b c, 0 < b → c/b ≤ w * threshold n p →
      SustainsBenefit (copyCycle p hp'.le σ hσ.1) otherVoters (benefitLoss (n-1) f) p b c) ∧
    ((¬ ∃ σ, SpanningCycle G σ) → ∀ (S : Policies G) b c, 0 < b →
        SustainsBenefit S otherVoters (benefitLoss (n-1) f) p b c →
      c/b ≤ w * (threshold n p - Routing.uniformGap n p)) := by
  have hw' : increment (benefitLoss (n-1) f) 0 = w := by
    simp [increment, benefitLoss, hw, show n-1-1 = n-2 by omega]
  have he (S : Policies G) (b c : ℝ) (hb : 0 < b) :
      SustainsBenefit S otherVoters (benefitLoss (n-1) f) p b c ↔ Sustains S p (b*w) c := by
    simpa only [hw'] using sustains_benefit_iff_scaled_additive (c := c) S hp hp' hb hf hconc
      (hw' ▸ hwpos)
  have hle (b c t : ℝ) : c/(b*w) ≤ t ↔ c/b ≤ w*t := by
    rw [← div_div, div_le_iff₀ hwpos, mul_comm t w]
  refine ⟨fun S b c hb h ↦ (hle ..).mp (((he S b c hb).mp h).cost_le_threshold
    (by omega) hp hp' (mul_pos hb hwpos)), ?_, ?_, ?_⟩
  · intro b c hb ht S
    rw [he S b c hb]
    apply sustains_at_threshold_iff hn hp hp' (mul_pos hb hwpos)
    rw [← div_div, div_eq_iff hwpos.ne', ht, mul_comm]
  · intro σ hσ b c hb ht
    exact (he _ b c hb).mpr (sustains_copy_cycle hp hp' σ hσ (mul_pos hb hwpos) ((hle ..).mpr ht))
  · intro hG S b c hb h
    exact (hle ..).mp (((he S b c hb).mp h).cost_le_sub_gap hn hp hp' (mul_pos hb hwpos) hG)

end ProgramEquilibrium
