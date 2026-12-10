module

public import ProgramEquilibrium.AdaptiveBenefit
public import ProgramEquilibrium.Supermodular
public import ProgramEquilibrium.UnanimityThreshold

/-! # Independent spoilage of a symmetric public good

Each missing contributor spoils provision independently with probability a. The
geometric column loss has a closed product formula, including unanimity at a = 1.
-/

@[expose] public section
namespace ProgramEquilibrium
open Finset

/-- Benefit remaining when j of the m other roots contribute. -/
noncomputable def spoilageBenefit (m : ℕ) (a : ℝ) (j : ℕ) := (1-a)^(m-j)

/-- Geometric cycle price when each missing contribution independently spoils provision. -/
noncomputable def spoilagePrice (n : ℕ) (p a : ℝ) :=
  1 - ∏ j ∈ range (n-1), (1-a*p^(j+1))

theorem spoilage_benefit_mono (m : ℕ) {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    Monotone (spoilageBenefit m a) := fun _ _ hj ↦ pow_le_pow_of_le_one
      (sub_nonneg.mpr ha.2) (sub_le_self 1 ha.1) (Nat.sub_le_sub_left hj _)

theorem spoilage_benefit_increment {m j : ℕ} (hj : j < m) (a : ℝ) :
    increment (spoilageBenefit m a) j = a * (1-a)^(m-(j+1)) := by
  unfold increment spoilageBenefit
  rw [show m-j = (m-(j+1))+1 by omega, pow_succ]
  ring

theorem spoilage_benefit_convex (m : ℕ) {a : ℝ} (ha : a ∈ Set.Icc 0 1) :
    MonotoneOn (increment (spoilageBenefit m a)) (Set.Iio m) := by
  intro i hi j hj hij
  rw [spoilage_benefit_increment hi, spoilage_benefit_increment hj]
  exact mul_le_mul_of_nonneg_left ((spoilage_benefit_mono m ha) (Nat.succ_le_succ hij)) ha.1

private theorem mean_spoilage {m : ℕ} (a : ℝ) (xs : List ℝ) {k : ℕ} (hk : k+xs.length ≤ m) :
    countMean xs (benefitLoss m (spoilageBenefit m a)) k =
      1 - (1-a)^k * (xs.map (fun x ↦ 1-a*x)).prod := by
  induction xs generalizing k with
  | nil =>
    have hkm : m-(m-k) = k := by simp at hk; omega
    simp [countMean, benefitLoss, spoilageBenefit, hkm]
  | cons x xs ih =>
    simp only [List.length_cons] at hk
    simp only [countMean, List.map_cons, List.prod_cons, ih (k := k) (by omega),
      ih (k := k+1) (by omega), pow_succ]
    ring

theorem cycle_spoilage_price (n : ℕ) (p a : ℝ) :
    countMean (cycleColumn n p) (benefitLoss (n-1) (spoilageBenefit (n-1) a)) 0 =
      spoilagePrice n p a := by
  rw [mean_spoilage _ _ (by simp [cycleColumn])]
  simp only [pow_zero, one_mul, cycleColumn, List.map_map, spoilagePrice]
  congr 1
  exact Multiset.prod_map_toList ..

variable {n : ℕ} {G : Network n} {p : ℝ} {a b c : ℝ}

/-- The closed product is the universal ceiling of the spoilage game. -/
theorem SustainsBenefit.spoilage_ceiling (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (hb : 0 < b) (ha : a ∈ Set.Icc 0 1) {S : Policies G}
    (h : SustainsBenefit S otherVoters (benefitLoss (n-1) (spoilageBenefit (n-1) a)) p b c) :
    c/b ≤ spoilagePrice n p a :=
  (h.supermodular_ceiling hn hp hp' hb (spoilage_benefit_mono _ ha)
    (spoilage_benefit_convex _ ha)).trans_eq (cycle_spoilage_price ..)

/-- At positive spoilage probability only spanning copy cycles attain the closed product price. -/
theorem spoilage_at_threshold_iff (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b)
    (ha : 0 < a) (ha' : a ≤ 1) (ht : c/b = spoilagePrice n p a) (S : Policies G) :
    SustainsBenefit S otherVoters (benefitLoss (n-1) (spoilageBenefit (n-1) a)) p b c ↔
      ∃ σ, ∃ hσ : SpanningCycle G σ, S = copyCycle p hp'.le σ hσ.1 := by
  apply supermodular_at_threshold_iff hn hp hp' hb (spoilage_benefit_mono _ ⟨ha.le,ha'⟩)
    (spoilage_benefit_convex _ ⟨ha.le,ha'⟩) _ (ht.trans (cycle_spoilage_price ..).symm)
  rw [increment_benefit_loss (by omega : 0 < n-1), spoilage_benefit_increment (by omega)]
  simpa [show n-1-(n-1-(0+1)+1) = 0 by omega] using ha

private theorem log_products {V : Type*} [DecidableEq V] [Fintype V] {p a : ℝ}
    (Q : Routing V p) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let g u := negLogSurvival (a*u)
    ConvexOn ℝ (Set.Icc 0 p) g ∧ MonotoneOn g (Set.Icc 0 p) ∧
      priceOfLog (Routing.cycleAggregate g p (Fintype.card V)) = spoilagePrice (Fintype.card V) p a ∧
      ∀ i, priceOfLog (Q.aggregate g i) = 1 - ∏ x ∈ univ.erase i, (1-a*Q.firstHit x i) := by
  let g u := negLogSurvival (a*u)
  have hm {x : ℝ} (hx : x ∈ Set.Icc 0 p) : a*x ∈ Set.Icc 0 p :=
    ⟨mul_nonneg ha hx.1, (mul_le_of_le_one_left hx.1 ha').trans hx.2⟩
  have hg : ConvexOn ℝ (Set.Icc 0 p) g := by
    refine ⟨convex_Icc .., fun x hx y hy s t hs ht hst ↦ ?_⟩
    have h := (neg_log_survival_convex Q.lt_one).2 (hm hx) (hm hy) hs ht hst
    simpa only [g, smul_eq_mul, mul_add, mul_left_comm a] using h
  have hmono : MonotoneOn g (Set.Icc 0 p) := fun _ hx _ hy h ↦
    (neg_log_survival_strict_mono Q.lt_one).monotoneOn (hm hx) (hm hy)
      (mul_le_mul_of_nonneg_left h ha)
  have hpow {k : ℕ} (hk : 0 < k) : p^k ∈ Set.Icc 0 p := ⟨pow_nonneg Q.positive.le _, by
    simpa using pow_le_pow_of_le_one Q.positive.le Q.lt_one.le hk⟩
  have hcy : priceOfLog (Routing.cycleAggregate g p (Fintype.card V)) =
      spoilagePrice (Fintype.card V) p a :=
    price_of_log_sum _ _ (fun k _ ↦ (hm (hpow (by omega : 0 < k+1))).2.trans_lt Q.lt_one)
  have hcol (i : V) : priceOfLog (Q.aggregate g i) = 1 - ∏ x ∈ univ.erase i,
      (1-a*Q.firstHit x i) := by
    apply price_of_log_sum
    intro x hx
    apply LT.lt.trans_le' Q.lt_one (hm ⟨(Q.first_hit_mem ..).1, ?_⟩).2
    rw [Q.first_hit_of_ne (ne_of_mem_erase hx)]
    simpa using Q.weighted_le x zero_le_one (fun y ↦ (Q.first_hit_mem y i).2)
  exact ⟨hg,hmono,hcy,hcol⟩

/-- Direct logarithmic proof of the product threshold at the routing level. -/
theorem Routing.critical_spoilage_iff {V : Type*} [DecidableEq V] [Fintype V] {p a : ℝ}
    (Q : Routing V p) (hn : 2 ≤ Fintype.card V) (ha : 0 < a) (ha' : a ≤ 1) :
    (∀ i, spoilagePrice (Fintype.card V) p a ≤
      1 - ∏ x ∈ univ.erase i, (1 - a * Q.firstHit x i)) ↔ ∃ σ, Q.OnCycle σ := by
  let g u := negLogSurvival (a*u)
  obtain ⟨hg,hmono,hcy,hcol⟩ := log_products Q ha.le ha'
  have hm {x : ℝ} (hx : x ∈ Set.Icc 0 p) : a*x ∈ Set.Icc 0 p :=
    ⟨mul_nonneg ha.le hx.1, (mul_le_of_le_one_left hx.1 ha').trans hx.2⟩
  have hpow {k : ℕ} (hk : 0 < k) : p^k ∈ Set.Icc 0 p := ⟨pow_nonneg Q.positive.le _, by
    simpa using pow_le_pow_of_le_one Q.positive.le Q.lt_one.le hk⟩
  have hpos : 0 < g (p^(Fintype.card V-1)) := by
    have h := neg_log_survival_strict_mono Q.lt_one (Set.left_mem_Icc.mpr Q.positive.le)
      (hm (hpow (by omega : 0 < Fintype.card V-1))) (mul_pos ha (pow_pos Q.positive _))
    simpa [g] using h
  rw [← Q.critical_aggregate_iff hn hg hmono (by simp) hpos]
  simp only [← hcy, ← hcol, price_of_log_strict_mono.le_iff_le]

/-- Any additive mean-exposure deficit transfers to the partly spoiled good,
with exponent scaled by the probability of spoilage per missing contribution. -/
theorem adaptive_spoilage_gap_of_deficit [Nonempty (Fin n)] (P : Profile G)
    (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) (ha : a ∈ Set.Icc 0 1)
    (h : AdaptiveBenefit P otherVoters (benefitLoss (n-1) (spoilageBenefit (n-1) a)) p b c)
    {δ : ℝ} (hd : (expectedRouting (openProfile P) hp hp' h.1).meanExposure ≤ threshold n p - δ) :
    c/b ≤ 1 - (1-spoilagePrice n p a) * Real.exp (a*δ) := by
  let Q := expectedRouting (openProfile P) hp hp' h.1
  let g u := negLogSurvival (a*u)
  obtain ⟨hg,_,hcy,hcol⟩ := log_products Q ha.1 ha.2
  have hline k : a*p^(k+1) ≤ g (p^(k+1)) := by
    have hlt := (mul_le_of_le_one_left (pow_nonneg hp.le (k+1)) ha.2).trans_lt
      (pow_lt_one₀ hp.le hp' (Nat.succ_ne_zero k))
    have := Real.log_le_sub_one_of_pos (sub_pos.mpr hlt)
    dsimp [g,negLogSurvival]
    linarith
  have hsum := Q.aggregate_deficit hg (by simp) ha.1 (fun k _ ↦ hline k)
  have hi : ∃ i, Q.aggregate g i ≤ Routing.cycleAggregate g p n - a*δ := by
    by_contra! hn
    have hlt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun i _ ↦ hn i
    have hmean : Q.meanExposure*n = ∑ i, Q.exposure i := by
      rw [Routing.meanExposure,Fintype.card_fin,div_mul_cancel₀ _ (by exact_mod_cast
        (Fintype.card_fin n ▸ Fintype.card_pos (α := Fin n)).ne')]
    change Q.meanExposure ≤ _ at hd
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum hlt
    rw [← hmean] at hsum
    dsimp [g] at hlt
    nlinarith only [hsum,hlt,mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)) ha.1]
  obtain ⟨i,hi⟩ := hi
  have ht := h.thinning hp hp' hb (benefit_loss_mono _ (spoilage_benefit_mono _ ha)) i
    (s := 1) ⟨zero_le_one,le_rfl⟩
  change c/b*1 ≤ thinnedLoss (Q.hitColumn i) _ 0 1 at ht
  rw [mul_one,thinned_loss_one,mean_spoilage _ _ (by simp),pow_zero,one_mul] at ht
  have he := price_of_log_strict_mono.monotone hi
  rw [hcol] at he
  have hv : ((Q.hitColumn i).map (fun x ↦ 1-a*x)).prod =
      ∏ x ∈ univ.erase i, (1-a*Q.firstHit x i) := by
    simp only [Routing.hitColumn,otherVoters,List.map_map]
    exact Multiset.prod_map_toList ..
  rw [hv] at ht
  apply ht.trans (he.trans_eq ?_)
  simp only [Fintype.card_fin] at hcy
  rw [← hcy]
  dsimp only [g]
  simp only [priceOfLog,neg_sub,sub_eq_add_neg (a*δ),Real.exp_add,sub_sub_cancel,mul_comm]

end ProgramEquilibrium
