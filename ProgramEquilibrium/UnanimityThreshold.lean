module

public import ProgramEquilibrium.Unanimity
public import ProgramEquilibrium.ConvexExposure
public import ProgramEquilibrium.Extremal
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Sharp price, policy rigidity and strict graph gap for unanimity benefits -/

@[expose] public section
namespace ProgramEquilibrium
open Finset Set
open scoped ENNReal

/-- Negative log survival converts products of no-hit probabilities to sums. -/
noncomputable def negLogSurvival (u : ℝ) := -Real.log (1 - u)

theorem neg_log_survival_convex {p : ℝ} (hp : p < 1) :
    ConvexOn ℝ (Icc 0 p) negLogSurvival := by
  refine ⟨convex_Icc .., fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1 - x ∈ Ioi (0 : ℝ) from sub_pos.mpr (hx.2.trans_lt hp))
    (show 1 - y ∈ Ioi (0 : ℝ) from sub_pos.mpr (hy.2.trans_lt hp)) ha hb hab
  simp only [negLogSurvival, smul_eq_mul] at h ⊢
  have he : a * (1-x) + b * (1-y) = 1 - (a*x+b*y) := by linarith
  rw [he] at h
  linarith

theorem neg_log_survival_strict_mono {p : ℝ} (hp : p < 1) :
    StrictMonoOn negLogSurvival (Icc 0 p) := by
  intro x _ y hy h
  exact neg_lt_neg (Real.log_lt_log (sub_pos.mpr (hy.2.trans_lt hp)) (by linarith))

@[simp] theorem neg_log_survival_zero : negLogSurvival 0 = 0 := by simp [negLogSurvival]

/-- The geometric unanimity price on n vertices. -/
noncomputable def unanimityThreshold (n : ℕ) (p : ℝ) :=
  1 - ∏ k ∈ range (n-1), (1 - p ^ (k+1))

/-- Convert summed negative log survival to a probability of loss. -/
noncomputable def priceOfLog (v : ℝ) := 1 - Real.exp (-v)

theorem price_of_log_strict_mono : StrictMono priceOfLog := fun _ _ h ↦
  sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) _

theorem price_of_log_sum {V : Type*} (s : Finset V) (h : V → ℝ)
    (hlt : ∀ i ∈ s, h i < 1) :
    priceOfLog (∑ i ∈ s, negLogSurvival (h i)) = 1 - ∏ i ∈ s, (1 - h i) := by
  simp only [priceOfLog, negLogSurvival, sum_neg_distrib, neg_neg]
  rw [← Real.log_prod (fun i hi ↦ (sub_pos.mpr (hlt i hi)).ne'),
    Real.exp_log (prod_pos fun i hi ↦ sub_pos.mpr (hlt i hi))]

private theorem priceOfLog_cycle (n : ℕ) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    priceOfLog (Routing.cycleAggregate negLogSurvival p n) = unanimityThreshold n p :=
  price_of_log_sum _ _ (fun _ _ ↦ pow_lt_one₀ hp.le hp' (by omega))

private theorem priceOfLog_column {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ}
    (Q : Routing V p) (i : V) :
    priceOfLog (Q.aggregate negLogSurvival i) = Q.unanimityPrice i := by
  apply price_of_log_sum
  intro x hx
  rw [Q.first_hit_of_ne (ne_of_mem_erase hx)]
  exact (by simpa using (Q.weighted_le x zero_le_one (fun y ↦ (Q.first_hit_mem y i).2)) :
    ∑ y, Q.weight x y * Q.firstHit y i ≤ p).trans_lt Q.lt_one

/-- Every column reaches the geometric unanimity price exactly on a full-budget spanning cycle. -/
theorem Routing.critical_unanimity_iff {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ}
    (Q : Routing V p) (hn : 2 ≤ Fintype.card V) :
    (∀ i, unanimityThreshold (Fintype.card V) p ≤ Q.unanimityPrice i) ↔ ∃ σ, Q.OnCycle σ := by
  have hpos : 0 < negLogSurvival (p ^ (Fintype.card V - 1)) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr (pow_lt_one₀ Q.positive.le Q.lt_one (by omega)))
      (sub_lt_self _ (pow_pos Q.positive _)))
  rw [← Q.critical_aggregate_iff hn (neg_log_survival_convex Q.lt_one)
    (neg_log_survival_strict_mono Q.lt_one).monotoneOn neg_log_survival_zero hpos]
  simp only [← priceOfLog_cycle (Fintype.card V) Q.positive Q.lt_one, ← priceOfLog_column,
    price_of_log_strict_mono.le_iff_le]

/-- On a spanning cycle each target has the same unanimity price. -/
theorem Routing.unanimity_price_on_cycle {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ}
    (Q : Routing V p) {σ : Equiv.Perm V} (h : Q.OnCycle σ) (i : V) :
    Q.unanimityPrice i = unanimityThreshold (Fintype.card V) p := by
  rw [← priceOfLog_column, Q.aggregate_on_cycle h, priceOfLog_cycle _ Q.positive Q.lt_one]

/-- At least one column has unanimity price at most the geometric benchmark. -/
theorem Routing.exists_unanimity_price_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {p : ℝ} (Q : Routing V p) : ∃ i, Q.unanimityPrice i ≤ unanimityThreshold (Fintype.card V) p := by
  obtain ⟨i, hi⟩ := Q.exists_aggregate_le (neg_log_survival_convex Q.lt_one)
    (neg_log_survival_strict_mono Q.lt_one).monotoneOn neg_log_survival_zero
  exact ⟨i, by simpa only [← priceOfLog_column Q, ← priceOfLog_cycle _ Q.positive Q.lt_one]
    using price_of_log_strict_mono.monotone hi⟩

variable {n : ℕ} {G : Network n} {p : ℝ} {b c : ℝ}

/-- Any sustaining profile is subject to the geometric unanimity price bound. -/
theorem SustainsUnanimity.cost_le_threshold {S : Policies G} (h : SustainsUnanimity S p b c)
    (hn : 0 < n) (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) :
    c / b ≤ unanimityThreshold n p := by
  let R := copyRouting S hp hp' h.1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := R.exists_unanimity_price_le
  exact ((sustains_unanimity_iff S hp hp' h.1 h.2.1 hb).mp h i).trans (by simpa using hi)

/-- A spanning copy cycle sustains every ratio up to and including the unanimity threshold. -/
theorem sustains_unanimity_copy_cycle (hp : 0 < p) (hp' : p < 1) (σ : Equiv.Perm (Fin n))
    (hσ : SpanningCycle G σ) (hb : 0 < b) (hc : c / b ≤ unanimityThreshold n p) :
    SustainsUnanimity (copyCycle p hp'.le σ hσ.1) p b c := by
  let S := copyCycle p hp'.le σ hσ.1
  have hs := budget_copy_cycle hp' σ hσ.1
  let R := copyRouting S hp hp' hs
  have hr : R.OnCycle σ := ⟨((spanning_cycle_iff σ).mp hσ).2, copy_weight_copy_cycle hp hp' σ hσ.1⟩
  apply (sustains_unanimity_iff S hp hp' hs (cooperates_copy_cycle hp hp' σ hσ.1) hb).mpr
  intro i
  change c / b ≤ R.unanimityPrice i
  rwa [← priceOfLog_column, R.aggregate_on_cycle hr, Fintype.card_fin,
    priceOfLog_cycle n R.positive R.lt_one]

/-- At the unanimity threshold the entire plan distribution must be a spanning copy cycle. -/
theorem sustains_unanimity_at_threshold_iff (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (hb : 0 < b) (hc : c / b = unanimityThreshold n p) (S : Policies G) :
    SustainsUnanimity S p b c ↔ ∃ σ, ∃ hσ : SpanningCycle G σ, S = copyCycle p hp'.le σ hσ.1 := by
  constructor
  · intro h
    let R := copyRouting S hp hp' h.1
    have hprice := (sustains_unanimity_iff S hp hp' h.1 h.2.1 hb).mp h
    obtain ⟨σ, hσ⟩ := (R.critical_unanimity_iff (by simpa using hn)).mp fun i ↦ by
      simpa only [Fintype.card_fin, ← hc] using hprice i
    have hwt (x) : R.weight x (σ x) = p := by simp [hσ.2]
    have hspan : SpanningCycle G σ := (spanning_cycle_iff σ).mpr
      ⟨fun x ↦ allowed_of_copy_weight_pos S (by change 0 < R.weight x (σ x); rw [hwt]; exact R.positive),
       hσ.1⟩
    exact ⟨σ, hspan, eq_copy_cycle_of_full_weight S hp hp' h.1 h.2.1 σ hspan.1 hwt⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact sustains_unanimity_copy_cycle hp hp' σ hσ hb hc.le

private theorem exists_log_column_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {p : ℝ} (Q : Routing V p) : ∃ i, Q.aggregate negLogSurvival i ≤
      Routing.cycleAggregate negLogSurvival p (Fintype.card V) -
        (threshold (Fintype.card V) p - Q.meanExposure) := by
  have hline (k : ℕ) : 1 * p ^ (k+1) ≤ negLogSurvival (p ^ (k+1)) := by
    have hlt := pow_lt_one₀ Q.positive.le Q.lt_one (show k + 1 ≠ 0 by omega)
    have h := Real.log_le_sub_one_of_pos (sub_pos.mpr hlt)
    unfold negLogSurvival
    linarith
  have hd := Q.aggregate_deficit (neg_log_survival_convex Q.lt_one) neg_log_survival_zero
    zero_le_one (fun k _ ↦ hline k)
  have hmean : Q.meanExposure * Fintype.card V = ∑ i, Q.exposure i :=
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  by_contra! h
  have hsum := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun i _ ↦ h i
  simp only [sum_const, card_univ, nsmul_eq_mul] at hsum
  nlinarith only [hd, hsum, hmean]

/-- A deficit in mean additive exposure lowers the least unanimity price by an
explicit exponential factor in the survival probability. -/
theorem Routing.exists_unanimity_price_le_of_deficit {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {p δ : ℝ} (Q : Routing V p)
    (hd : Q.meanExposure ≤ threshold (Fintype.card V) p - δ) :
    ∃ i, Q.unanimityPrice i ≤ 1 - (1-unanimityThreshold (Fintype.card V) p) * Real.exp δ := by
  obtain ⟨i,hi⟩ := exists_log_column_le Q
  refine ⟨i,?_⟩
  rw [← priceOfLog_column, ← priceOfLog_cycle _ Q.positive Q.lt_one]
  have he := price_of_log_strict_mono.monotone (hi.trans
    (sub_le_sub_left (by linarith : δ ≤ threshold (Fintype.card V) p - Q.meanExposure) _))
  simpa only [priceOfLog, neg_sub, sub_eq_add_neg δ, Real.exp_add, sub_sub_cancel, mul_comm] using he

/-- The uniform gap in mean ordinary exposure gives a uniform strict unanimity price gap
on any graph without a spanning cycle. -/
theorem unanimity_strict_gap (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (hG : ¬ ∃ σ, SpanningCycle G σ) :
    ∃ t : ℝ, t < unanimityThreshold n p ∧ ∀ (b c : ℝ), 0 < b →
      ∀ S : Policies G, SustainsUnanimity S p b c → c / b ≤ t := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨Q, hE, hmax⟩ := Routing.exists_max_mean_exposure G
    (by exact_mod_cast hp : 0 < (p : ℝ)) (by exact_mod_cast hp')
  let δ := threshold (Fintype.card (Fin n)) (p : ℝ) - Q.meanExposure
  have hδ : 0 < δ := by
    apply sub_pos.mpr
    refine lt_of_le_of_ne (Q.mean_exposure_le Fintype.card_pos) fun he ↦ ?_
    obtain ⟨σ,hσ⟩ := Q.exists_on_cycle_of_mean_eq (by simpa using hn) he
    exact hG ⟨σ, (spanning_cycle_iff σ).mpr ⟨fun x ↦ hE x _ (by simpa [hσ.2] using Q.positive),
      hσ.1⟩⟩
  refine ⟨priceOfLog (Routing.cycleAggregate negLogSurvival p n - δ), ?_, ?_⟩
  · rw [← priceOfLog_cycle n Q.positive Q.lt_one]
    exact price_of_log_strict_mono (sub_lt_self _ hδ)
  · intro b c hb S h
    let R := copyRouting S hp hp' h.1
    have hm := hmax R fun _ _ hpos ↦ allowed_of_copy_weight_pos S hpos
    obtain ⟨i, hi⟩ := exists_log_column_le R
    have hprice := (sustains_unanimity_iff S hp hp' h.1 h.2.1 hb).mp h i
    change c / b ≤ R.unanimityPrice i at hprice
    rw [← priceOfLog_column] at hprice
    apply hprice.trans (price_of_log_strict_mono.monotone (hi.trans ?_))
    dsimp only [δ]
    simp only [Fintype.card_fin] at *
    linarith

end ProgramEquilibrium
