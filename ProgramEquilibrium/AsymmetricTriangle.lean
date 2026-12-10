module

public import ProgramEquilibrium.WeakCallerPrice
public import ProgramEquilibrium.BenefitPrice

/-! # Mixed routing with player-specific pivotal contributors -/

@[expose] public section
namespace ProgramEquilibrium.AsymmetricTriangle
open Finset
open scoped ENNReal
open Routing.WeakCaller (triangle)

/-- Player 0 needs player 1's contribution; players 1 and 2 each need player 0's. -/
def pivotal : Fin 3 → Fin 3 := ![1,0,0]

abbrev voters (i : Fin 3) := [pivotal i]
abbrev loss := benefitLoss 1 (fun k : ℕ ↦ (k : ℝ))

private theorem singleton_mean (w : Fin 3 → ℝ) (i : Fin 3) :
    countMean ((voters i).map w) loss 0 = w (pivotal i) := by
  simp [voters,countMean,loss,benefitLoss]

private theorem pivotal_test {p : ℝ} (hp : 0 < p) (hp' : p < 1) (S : Policies triangle)
    (hs : WithinBudget S p) (hc : Cooperates (install S)) {b c : ℝ} (hb : 0 < b) :
    SustainsBenefit S voters loss p b c ↔
      ∀ i, c/b ≤ (copyRouting S hp hp' hs).firstHit (pivotal i) i := by
  let R := copyRouting S hp hp' hs
  constructor
  · intro h i
    have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    have hd := h.2.2 i (bernoulliDefect _ i 1 h₁.2)
    dsimp only at hd
    rw [singleton_mean, missing_prob_bernoulli S hp hp' hs hc i _ h₁,
      missing_prob_bernoulli S hp hp' hs hc i _ h₁, Routing.first_hit_self] at hd
    exact (div_le_iff₀ hb).mpr (by simpa [mul_comm] using hd)
  · intro h
    refine ⟨hs,hc,fun i d ↦ ?_⟩
    let P := replace (install S) i d
    let x := pivotal i
    dsimp only
    rw [singleton_mean]
    have he := prob_contribute_replace S hp hp' hs hc i d x
    have hr : 0 ≤ divergence P i := by rw [divergence_eq_missing_mass]; positivity
    have hm := (routing S hp hp' hs).first_hit_mono R (copy_weight_le_route S) x i
    have hown : missingProb P i = (mass P i false).toReal + divergence P i := by
      unfold missingProb divergence; ring
    have hloss : R.firstHit x i * missingProb P i ≤ missingProb P x := by
      change (mass P x true).toReal = 1-R.firstHit x i*(mass P i false).toReal -
        (routing S hp hp' hs).firstHit x i*divergence P i at he
      rw [hown]
      unfold missingProb
      linarith only [he,mul_le_mul_of_nonneg_right hm hr]
    have hcost := mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp (h i)) (missing_prob_mem P i).1
    exact hcost.trans (by simpa [R,x,mul_comm,mul_left_comm,mul_assoc] using
      mul_le_mul_of_nonneg_left hloss hb.le)

private noncomputable def weights (p : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0,p-p/(2-p),p/(2-p)],![p,0,0],![0,p,0]]

private theorem split_le {p : ℝ} (hp : 0 < p) (hp' : p < 1) : p/(2-p) ≤ p := by
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith only [mul_nonneg hp.le (sub_nonneg.mpr hp'.le)]

private noncomputable def splitRouting (p : ℝ) (hp : 0 < p) (hp' : p < 1) : Routing (Fin 3) p where
  weight := weights p
  nonneg x j := by
    have ha := sub_nonneg.mpr (split_le hp hp')
    have hb := div_nonneg hp.le (by linarith : 0 ≤ 2-p)
    fin_cases x <;> fin_cases j <;> first | exact ha | exact hb | exact hp.le | exact le_rfl
  row_le x := by fin_cases x <;> simp [weights,Fin.sum_univ_three]
  positive := hp
  lt_one := hp'

private theorem split_hits {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    let Q := splitRouting p hp hp'
    let t := p/(2-p)
    Q.firstHit 1 0 = p ∧ Q.firstHit 0 1 = t ∧ Q.firstHit 0 2 = t/(1-(p-t)*p) := by
  let Q := splitRouting p hp hp'
  have eqn (x j : Fin 3) (hn : x ≠ j) := Q.first_hit_of_ne hn
  have h₁₀ := eqn 1 0 (by decide)
  have h₂₁ := eqn 2 1 (by decide)
  have h₀₁ := eqn 0 1 (by decide)
  have h₀₂ := eqn 0 2 (by decide)
  have h₁₂ := eqn 1 2 (by decide)
  simp only [Fin.sum_univ_three] at h₁₀ h₂₁ h₀₁ h₀₂ h₁₂
  change Q.firstHit 1 0 = p*_ + 0*_ + 0*_ at h₁₀
  change Q.firstHit 2 1 = 0*_ + p*_ + 0*_ at h₂₁
  change Q.firstHit 0 1 = 0*_ + (p-p/(2-p))*_ + p/(2-p)*_ at h₀₁
  change Q.firstHit 0 2 = 0*_ + (p-p/(2-p))*_ + p/(2-p)*_ at h₀₂
  change Q.firstHit 1 2 = p*_ + 0*_ + 0*_ at h₁₂
  simp only [Routing.first_hit_self,zero_mul,zero_add,add_zero,mul_one] at h₁₀ h₂₁ h₀₁ h₀₂ h₁₂
  refine ⟨h₁₀,?_,?_⟩
  · rw [h₀₁,h₂₁]
    have hden : 2-p ≠ 0 := by linarith
    field_simp
    ring
  · have ht := div_pos hp (by linarith : 0 < 2-p)
    have hlt := (mul_le_of_le_one_left hp.le (by linarith : p-p/(2-p) ≤ 1)).trans_lt hp'
    apply (eq_div_iff (sub_pos.mpr hlt).ne').mpr
    rw [h₁₂] at h₀₂
    linarith only [h₀₂]

/-- With one named pivotal voter per player, the split copy policy has exact price p/(2-p).
Even restricting just player 0 to one possible successor bounds the price by p²,
so every spanning cycle is strictly worse. -/
theorem asymmetric_prices {p : ℝ} (hp : 0 < p) (hp' : p < 1) (b : ℝ) (hb : 0 < b) :
    (∃ S : Policies triangle, ∀ c, SustainsBenefit S voters loss p b c ↔ c/b ≤ p / (2 - p)) ∧
      (∀ (S : Policies triangle) c, (∃ j, ∀ k, k ≠ j → route S 0 k = 0) →
        SustainsBenefit S voters loss p b c → c/b ≤ p ^ 2) ∧ p ^ 2 < p / (2 - p) := by
  have hr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hr' : (p : ℝ) < 1 := by exact_mod_cast hp'
  let Q := splitRouting p hr hr'
  have hg (x j : Fin 3) (h : 0 < Q.weight x j) : triangle x j := by
    intro he
    subst j
    fin_cases x <;> exact (lt_irrefl 0 h)
  refine ⟨⟨Q.copyPolicy triangle,?_⟩,?_,?_⟩
  · intro c
    rw [pivotal_test hp hp' _ (Q.budget_copy_policy hg) (Q.cooperates_copy_policy hg) hb,
      Q.copy_routing_copy_policy hg]
    obtain ⟨h₀,h₁,h₂⟩ := split_hits hr hr'
    let t := (p:ℝ)/(2-p)
    have ht : 0 < t := div_pos hr (by linarith)
    have ha : 0 ≤ (p:ℝ)-t := sub_nonneg.mpr (split_le hr hr')
    have hden : 0 < 1-((p:ℝ)-t)*p :=
      sub_pos.mpr ((mul_le_of_le_one_left hr.le (by linarith)).trans_lt hr')
    constructor
    · exact fun h ↦ (h 1).trans_eq h₁
    · intro h i
      apply h.trans
      fin_cases i
      · exact (split_le hr hr').trans_eq h₀.symm
      · exact h₁.ge
      · change t ≤ Q.firstHit 0 2
        rw [h₂]
        apply (le_div_iff₀ hden).mpr
        nlinarith only [mul_nonneg ht.le (mul_nonneg ha hr.le)]
  · rintro S c ⟨j,hj⟩ h
    let R := copyRouting S hp hp' h.1
    obtain ⟨i,hi,hi₀,hji⟩ : ∃ i : Fin 3, pivotal i = 0 ∧ 0 ≠ i ∧ j ≠ i := by
      by_cases h : j = 1
      · exact ⟨2,rfl,by decide,h ▸ (by decide)⟩
      · exact ⟨1,rfl,by decide,h⟩
    have hn := (pivotal_test hp hp' S h.1 h.2.1 hb).mp h i
    change c/b ≤ R.firstHit (pivotal i) i at hn
    rw [hi,R.first_hit_of_ne hi₀] at hn
    have hhit : R.firstHit j i ≤ p := by
      rw [R.first_hit_of_ne hji]
      simpa using R.weighted_le j zero_le_one (fun y ↦ (R.first_hit_mem y i).2)
    have hz (k) (hk : k ≠ j) : R.weight 0 k = 0 := le_antisymm
      ((copy_weight_le_route S 0 k).trans_eq (by simp [hj k hk])) (R.nonneg ..)
    calc
      c/b ≤ ∑ k, R.weight 0 k * R.firstHit k i := hn
      _ ≤ ∑ k, R.weight 0 k * (p:ℝ) := by
        apply sum_le_sum
        intro k _
        by_cases he : k = j
        · exact he ▸ mul_le_mul_of_nonneg_left hhit (R.nonneg ..)
        · simp [hz k he]
      _ ≤ (p:ℝ)^2 := by simpa [← sum_mul,pow_two] using mul_le_mul_of_nonneg_right (R.row_le 0) hr.le
  · apply (lt_div_iff₀ (by linarith : 0 < 2-(p:ℝ))).mpr
    nlinarith only [mul_pos hr (sq_pos_of_pos (sub_pos.mpr hr'))]

end ProgramEquilibrium.AsymmetricTriangle
