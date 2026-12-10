module

public import ProgramEquilibrium.BenefitThinning
public import ProgramEquilibrium.ConvexExposure

/-! # Sharp deviation tests for symmetric benefits

Bernoulli replacements realize every thinning parameter. The derivative at zero gives
a universal upper bound. For submodular benefits it is sufficient, while for
supermodular benefits the constant-defection endpoint is sufficient.
-/

@[expose] public section
namespace ProgramEquilibrium
open Set
open scoped ENNReal
variable {n : ℕ} {G : Network n} {p : ℝ} {b c : ℝ}

/-- Off-diagonal probabilities of hitting i from independent roots. -/
noncomputable def Routing.hitColumn {p : ℝ} (Q : Routing (Fin n) p) (i : Fin n) :=
  (otherVoters i).map (fun x ↦ Q.firstHit x i)

theorem Routing.hit_column_mem {p : ℝ} (Q : Routing (Fin n) p) (i : Fin n) :
    ∀ x ∈ Q.hitColumn i, x ∈ Icc 0 1 := by
  intro _ h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  exact Q.first_hit_mem x i

@[simp] theorem Routing.hit_column_length {p : ℝ} (Q : Routing (Fin n) p) (i : Fin n) :
    (Q.hitColumn i).length = n-1 := by simp [hitColumn, otherVoters]

@[simp] theorem Routing.hit_column_sum {p : ℝ} (Q : Routing (Fin n) p) (i : Fin n) :
    (Q.hitColumn i).sum = Q.exposure i := by
  classical
  exact Multiset.sum_map_toList ..

/-- Nash equilibrium against every replacement reduces to all immediate Bernoulli tests. -/
theorem sustains_benefit_iff_voter_thinning (voters : Fin n → List (Fin n)) (S : Policies G) (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (hc : Cooperates (install S)) (hb : 0 < b)
    {l : ℕ → ℝ} (hl : Monotone l) :
    SustainsBenefit S voters l p b c ↔ ∀ i s, s ∈ Icc 0 1 →
      c / b * s ≤ thinnedLoss ((voters i).map (fun x ↦ (copyRouting S hp hp' hs).firstHit x i)) l 0 s := by
  let R := copyRouting S hp hp' hs
  constructor
  · intro h i s he
    have hd := h.2.2 i (bernoulliDefect _ i s he.2)
    dsimp only at hd
    rw [funext (fun x ↦ missing_prob_bernoulli S hp hp' hs hc i x he)] at hd
    simp only [Routing.first_hit_self, mul_one] at hd
    rw [thinnedLoss, List.map_map]
    exact le_of_eq_of_le (by ring : c / b * s = c*s / b)
      ((div_le_iff₀ hb).mpr (by simpa [mul_comm, Function.comp_def] using hd))
  · intro h
    refine ⟨hs, hc, fun i d ↦ ?_⟩
    let P := replace (install S) i d
    let s := missingProb P i
    have he := missing_prob_mem P i
    have hr : 0 ≤ divergence P i := by rw [divergence_eq_missing_mass]; positivity
    have hdom (x) : s * R.firstHit x i ≤ missingProb P x := by
      have hx := prob_contribute_replace S hp hp' hs hc i d x
      have hm := (routing S hp hp' hs).first_hit_mono R (copy_weight_le_route S) x i
      change (mass P x true).toReal = 1 - R.firstHit x i * (mass P i false).toReal -
        (routing S hp hp' hs).firstHit x i * divergence P i at hx
      have hown : s = (mass P i false).toReal + divergence P i := by
        dsimp [s, missingProb, divergence]; ring
      unfold missingProb
      rw [hown]
      nlinarith only [hx, mul_le_mul_of_nonneg_right hm hr]
    have hm := count_mean_mono_prob (voters i) (q := fun x ↦ s * R.firstHit x i)
      (r := missingProb P) (k := 0) (l := l) (fun x _ ↦ mul_nonneg he.1 (R.first_hit_mem x i).1)
      (fun x _ ↦ (missing_prob_mem P x).2) (fun x _ ↦ hdom x) (fun _ _ _ ↦ hl (Nat.le_succ _))
    have hi := h i s he
    change c / b * s ≤ thinnedLoss ((voters i).map (fun x ↦ R.firstHit x i)) l 0 s at hi
    simp only [thinnedLoss, List.map_map, Function.comp_def] at hi
    have hfinal := mul_le_mul_of_nonneg_right (hi.trans hm) hb.le
    convert hfinal using 1 <;> dsimp only [s,P] <;> field_simp

/-- Nash equilibrium against every replacement reduces to all immediate Bernoulli tests. -/
theorem sustains_benefit_iff_thinning (S : Policies G) (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (hc : Cooperates (install S)) (hb : 0 < b)
    {l : ℕ → ℝ} (hl : Monotone l) :
    SustainsBenefit S otherVoters l p b c ↔ ∀ i s, s ∈ Icc 0 1 →
      c / b * s ≤ thinnedLoss ((copyRouting S hp hp' hs).hitColumn i) l 0 s :=
  sustains_benefit_iff_voter_thinning otherVoters S hp hp' hs hc hb hl

theorem benefit_loss_mono (m : ℕ) {f : ℕ → ℝ} (hf : Monotone f) :
    Monotone (benefitLoss m f) := fun _ _ h ↦ sub_le_sub_left (hf (Nat.sub_le_sub_left h _)) _

theorem increment_benefit_loss {m j : ℕ} (hj : j < m) (f : ℕ → ℝ) :
    increment (benefitLoss m f) j = increment f (m-(j+1)) := by
  simp only [increment, benefitLoss, show m-(j+1)+1 = m-j by omega]
  ring

/-- The marginal loss from one missing contributor bounds each copy-routing column. -/
theorem SustainsBenefit.cost_le_marginal {S : Policies G} (hp : 0 < p) (hp' : p < 1)
    (hb : 0 < b) {l : ℕ → ℝ} (hl : Monotone l) (hz : l 0 = 0)
    (h : SustainsBenefit S otherVoters l p b c) (i : Fin n) :
    c / b ≤ increment l 0 * (copyRouting S hp hp' h.1).exposure i := by
  simpa using le_marginal_of_thinned_loss hz
    ((sustains_benefit_iff_thinning S hp hp' h.1 h.2.1 hb hl).mp h i)

/-- Submodular benefits reduce exactly to the additive incentive with the top marginal. -/
theorem sustains_benefit_submodular_iff (S : Policies G) (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (hc : Cooperates (install S)) (hb : 0 < b)
    {f : ℕ → ℝ} (hf : Monotone f) (hconc : AntitoneOn (increment f) (Iio (n-1))) :
    SustainsBenefit S otherVoters (benefitLoss (n-1) f) p b c ↔
      ∀ i, c/b ≤ increment (benefitLoss (n-1) f) 0 * (copyRouting S hp hp' hs).exposure i := by
  let l := benefitLoss (n-1) f
  have hz : l 0 = 0 := by simp [l, benefitLoss]
  constructor
  · exact fun h ↦ h.cost_le_marginal hp hp' hb (benefit_loss_mono _ hf) hz
  · intro h
    apply (sustains_benefit_iff_thinning S hp hp' hs hc hb (benefit_loss_mono _ hf)).mpr
    intro i s he
    let R := copyRouting S hp hp' hs
    have hconv := convex_on_thinned_loss (R.hit_column_mem i) (l := l) (k := 0) fun j _ hj ↦ by
      simp only [Routing.hit_column_length, zero_add] at hj
      rw [increment_benefit_loss (by omega : j < n-1), increment_benefit_loss hj]
      apply hconc <;> (try simp only [mem_Iio]) <;> omega
    exact (mul_le_mul_of_nonneg_right (h i) he.1).trans (by
      simpa using thinned_loss_ge_tangent hz hconv he)

/-- Constant defection binds for every symmetric supermodular benefit. -/
theorem sustains_benefit_supermodular_iff (S : Policies G) (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (hc : Cooperates (install S)) (hb : 0 < b)
    {f : ℕ → ℝ} (hf : Monotone f) (hconv : MonotoneOn (increment f) (Iio (n-1))) :
    SustainsBenefit S otherVoters (benefitLoss (n-1) f) p b c ↔
      ∀ i, c/b ≤ countMean ((copyRouting S hp hp' hs).hitColumn i) (benefitLoss (n-1) f) 0 := by
  let l := benefitLoss (n-1) f
  have hz : l 0 = 0 := by simp [l, benefitLoss]
  rw [sustains_benefit_iff_thinning S hp hp' hs hc hb (benefit_loss_mono _ hf)]
  constructor
  · exact fun h i ↦ by simpa using h i 1 (right_mem_Icc.mpr zero_le_one)
  · intro h i s he
    let R := copyRouting S hp hp' hs
    have hconc := concave_on_thinned_loss (R.hit_column_mem i) (l := l) (k := 0) fun j _ hj ↦ by
      simp only [Routing.hit_column_length, zero_add] at hj
      rw [increment_benefit_loss hj, increment_benefit_loss (by omega : j < n-1)]
      apply hconv <;> (try simp only [mem_Iio]) <;> omega
    exact (mul_le_mul_of_nonneg_right (h i) he.1).trans (thinned_loss_ge_chord hz hconc he)

/-- With positive top marginal, the submodular game has exactly the same sustaining
policies as the additive game with the benefit coefficient scaled by that marginal.
In particular the additive ceiling, equality characterization, and uniform gap apply. -/
theorem sustains_benefit_iff_scaled_additive (S : Policies G) (hp : 0 < p) (hp' : p < 1)
    (hb : 0 < b) {f : ℕ → ℝ} (hf : Monotone f) (hconc : AntitoneOn (increment f) (Iio (n-1)))
    (hw : 0 < increment (benefitLoss (n-1) f) 0) :
    SustainsBenefit S otherVoters (benefitLoss (n-1) f) p b c ↔
      Sustains S p (b * increment (benefitLoss (n-1) f) 0) c := by
  let w := increment (benefitLoss (n-1) f) 0
  have heq (hs : WithinBudget S p) (hc : Cooperates (install S)) :
      SustainsBenefit S otherVoters (benefitLoss (n-1) f) p b c ↔
        Nash (install S) (b*w) c := by
    rw [sustains_benefit_submodular_iff S hp hp' hs hc hb hf hconc,
      nash_iff_exposure S hp hp' hs hc (mul_pos hb hw)]
    apply forall_congr'
    intro i
    rw [div_le_iff₀ hb, div_le_iff₀ (mul_pos hb hw)]
    simp only [mul_comm, mul_assoc]
  exact ⟨fun h ↦ ⟨h.1,h.2.1,(heq h.1 h.2.1).mp h⟩,
    fun h ↦ (heq h.1 h.2.1).mpr h.2.2⟩

/-- The list of independent failure probabilities at a target on a full-budget cycle. -/
noncomputable def cycleColumn (n : ℕ) (p : ℝ) :=
  (Finset.range (n-1)).toList.map (fun k ↦ p^(k+1))

theorem count_mean_perm {xs ys : List ℝ} (hp : xs.Perm ys) (l : ℕ → ℝ) (k : ℕ) :
    countMean xs l k = countMean ys l k := by
  induction hp generalizing k with
  | nil => rfl
  | cons x _ ih => simp only [countMean, ih]
  | swap x y xs => simp only [countMean]; ring
  | trans _ _ h₁ h₂ => exact (h₁ k).trans (h₂ k)

/-- The aggregate identity for arbitrary test functions determines the whole cycle column. -/
theorem Routing.hit_column_on_cycle {p : ℝ} (Q : Routing (Fin n) p)
    {σ : Equiv.Perm (Fin n)} (hs : Q.OnCycle σ) (i : Fin n) :
    (Q.hitColumn i).Perm (cycleColumn n p) := by
  classical
  apply List.perm_iff_count.mpr
  intro a
  let g := fun x : ℝ ↦ if x = a then (1:ℝ) else 0
  have hcount (xs : List ℝ) : (xs.map g).sum = (xs.count a : ℝ) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons]
      by_cases he : x = a <;> simp [g, he, add_comm]
  have he := Q.aggregate_on_cycle hs i g
  rw [Fintype.card_fin] at he
  apply Nat.cast_injective (R := ℝ)
  rw [← hcount, ← hcount]
  simp only [hitColumn, cycleColumn, otherVoters, List.map_map]
  simpa only [Finset.toList, Multiset.sum_map_toList, aggregate, cycleAggregate,
    Finset.sum_eq_multiset_sum, Function.comp_def] using he

/-- Every spanning copy cycle sustains the supermodular loss at the geometric column. -/
theorem sustains_benefit_supermodular_copy_cycle (hp : 0 < p) (hp' : p < 1)
    {σ : Equiv.Perm (Fin n)} (hσ : SpanningCycle G σ) (hb : 0 < b)
    {f : ℕ → ℝ} (hf : Monotone f) (hconv : MonotoneOn (increment f) (Iio (n-1)))
    (ht : c/b ≤ countMean (cycleColumn n p) (benefitLoss (n-1) f) 0) :
    SustainsBenefit (copyCycle p hp'.le σ hσ.1) otherVoters (benefitLoss (n-1) f) p b c := by
  let S := copyCycle p hp'.le σ hσ.1
  have hs := budget_copy_cycle hp' σ hσ.1
  let R := copyRouting S hp hp' hs
  have hr : R.OnCycle σ := ⟨((spanning_cycle_iff σ).mp hσ).2, copy_weight_copy_cycle hp hp' σ hσ.1⟩
  apply (sustains_benefit_supermodular_iff S hp hp' hs (cooperates_copy_cycle hp hp' σ hσ.1)
    hb hf hconv).mpr
  intro i
  exact ht.trans_eq (count_mean_perm (R.hit_column_on_cycle hr i) _ _).symm

end ProgramEquilibrium
