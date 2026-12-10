module

public import ProgramEquilibrium.AdaptivePrice

/-! # Loop deletion, relabeling, and finite-horizon graph prices -/

@[expose] public section
namespace ProgramEquilibrium
open Finset Filter
variable {n : ℕ} {p : ℝ}

/-- Remove self-calls by conditioning on the first non-self transition, retaining the
same upper budget. This transformation preserves all first-hit columns. -/
theorem Routing.exists_loopless_same_hits {V : Type*} [Fintype V] [DecidableEq V] (Q : Routing V p) :
    ∃ R : Routing V p, (∀ x, R.weight x x = 0) ∧
      (∀ x j, 0 < R.weight x j → 0 < Q.weight x j) ∧ R.firstHit = Q.firstHit := by
  have hdiag (x) : 0 ≤ Q.weight x x ∧ Q.weight x x ≤ p :=
    ⟨Q.nonneg .., (single_le_sum (fun j _ ↦ Q.nonneg x j) (mem_univ x)).trans (Q.row_le x)⟩
  have hd (x) : 0 < 1-Q.weight x x := sub_pos.mpr ((hdiag x).2.trans_lt Q.lt_one)
  let R : Routing V p := {
    weight := fun x j ↦ if j=x then 0 else Q.weight x j/(1-Q.weight x x)
    nonneg := fun x j ↦ by split <;> first | rfl | exact div_nonneg (Q.nonneg ..) (hd x).le
    positive := Q.positive
    lt_one := Q.lt_one
    row_le := fun x ↦ by
      rw [← sum_erase_add _ _ (mem_univ x)]
      simp only [↓reduceIte, add_zero]
      rw [sum_congr rfl (fun j hj ↦ ite_eq_right (ne_of_mem_erase hj)), ← sum_div, div_le_iff₀ (hd x)]
      have hs := sum_erase_add univ (Q.weight x) (mem_univ x)
      nlinarith only [hs, Q.row_le x, mul_nonneg (hdiag x).1 (sub_nonneg.mpr Q.lt_one.le)] }
  refine ⟨R, fun x ↦ ite_eq_left rfl, fun x j h ↦ ?_, ?_⟩
  · by_cases he : j=x
    · simp [R, he] at h
    · exact (div_pos_iff_of_pos_right (hd x)).mp (by simpa [R,he] using h)
  · funext x i
    symm
    apply congrFun (R.first_hit_unique i (fun x ↦ Q.firstHit x i) ?_) x
    funext y
    by_cases hy : y=i
    · simp [hy, Routing.hitStep]
    · rw [Routing.hitStep, ite_eq_right hy, ← sum_erase_add _ _ (mem_univ y)]
      simp only [R, ↓reduceIte, zero_mul, add_zero]
      rw [sum_congr rfl (fun j hj ↦ by
        rw [ite_eq_right (ne_of_mem_erase hj), div_mul_eq_mul_div]), ← sum_div, div_eq_iff (hd y).ne']
      have hs := sum_erase_add univ (fun j ↦ Q.weight y j*Q.firstHit j i) (mem_univ y)
      rw [← Q.first_hit_of_ne hy] at hs
      linarith only [hs]

/-- First hit by time t, including observation of the initial vertex. -/
noncomputable def Routing.hitBy {V : Type*} [Fintype V] [DecidableEq V] (Q : Routing V p) :
    ℕ → V → V → ℝ
  | 0, x, i => if x=i then 1 else 0
  | t+1, x, i => Q.hitStep i (fun j ↦ Q.hitBy t j i) x

/-- The omitted first-hit mass is at most the cost of surviving t+1 calls. -/
theorem Routing.hit_by_error {V : Type*} [Fintype V] [DecidableEq V] (Q : Routing V p)
    (t : ℕ) (x i : V) : Q.firstHit x i - Q.hitBy t x i ∈ Set.Icc 0 (p^(t+1)) := by
  induction t generalizing x with
  | zero =>
    by_cases hx : x=i
    · simp [hx, hitBy, Q.positive.le]
    · simp only [hitBy, ite_eq_right hx, sub_zero]
      refine ⟨(Q.first_hit_mem x i).1, ?_⟩
      rw [Q.first_hit_of_ne hx]
      simpa using Q.weighted_le x zero_le_one (fun j ↦ (Q.first_hit_mem j i).2)
  | succ t ih =>
    by_cases hx : x=i
    · simp [hx, hitBy, hitStep, pow_nonneg Q.positive.le]
    · rw [Q.first_hit_of_ne hx, hitBy, hitStep, ite_eq_right hx, ← sum_sub_distrib]
      simp only [← mul_sub]
      exact ⟨sum_nonneg fun j _ ↦ mul_nonneg (Q.nonneg x j) (ih j).1,
        (Q.weighted_le _ (pow_nonneg Q.positive.le _) (fun j ↦ (ih j).2)).trans_eq (pow_succ' ..).symm⟩

/-- Optimizing finite-horizon first hits gives lower polynomial approximations to the
additive graph price over exactly the same row simplices. -/
noncomputable def truncatedGraphPrice [Nonempty (Fin n)] (G : Network n) (p : ℝ) (t : ℕ) :=
  sSup {r | ∃ Q : Routing (Fin n) p, (∀ x j, 0 < Q.weight x j → G x j) ∧
    r = Routing.leastExposure (Q.hitBy t)}

/-- The graph-price approximation works at every horizon, also after optimizing the routing. -/
theorem truncated_graph_price_error [Nonempty (Fin n)] (G : Network n) (hp : 0 < p)
    (hp' : p < 1) (t : ℕ) : graphPrice G p - truncatedGraphPrice G p t ∈
      Set.Icc 0 ((n-1 : ℕ)*p^(t+1)) := by
  obtain ⟨A,hA,he,hm⟩ := Routing.graph_value_attained G hp hp' _ Routing.continuous_least_exposure
  let X := {r | ∃ Q : Routing (Fin n) p, (∀ x j, 0 < Q.weight x j → G x j) ∧
    r = Routing.leastExposure (Q.hitBy t)}
  have ha : Routing.leastExposure (A.hitBy t) ∈ X := ⟨A,hA,rfl⟩
  have hle {Q : Routing (Fin n) p} : Routing.leastExposure (Q.hitBy t) ≤ Routing.leastExposure Q.firstHit := by
    apply le_inf' univ_nonempty
    intro i _
    exact (inf'_le _ (mem_univ i)).trans (sum_le_sum (s := univ.erase i)
      fun x _ ↦ sub_nonneg.mp (Q.hit_by_error t x i).1)
  have hbd (r) (hr : r ∈ X) : r ≤ graphPrice G p := by
    obtain ⟨Q,hQ,rfl⟩ := hr
    exact hle.trans (hm Q hQ)
  change graphPrice G p - sSup X ∈ _
  refine ⟨sub_nonneg.mpr (csSup_le ⟨_,ha⟩ hbd), ?_⟩
  have hopt := le_csSup (show BddAbove X from ⟨graphPrice G p, fun r hr ↦ hbd r hr⟩) ha
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty
    (fun i ↦ ∑ x ∈ univ.erase i, A.hitBy t x i)
  have hcol : graphPrice G p ≤ A.exposure i := he.trans_le (inf'_le _ (mem_univ i))
  have err := sum_le_sum (s := univ.erase i) (fun x _ ↦ (A.hit_by_error t x i).2)
  simp only [sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ i), card_univ,
    Fintype.card_fin, nsmul_eq_mul] at err
  change Routing.leastExposure (A.hitBy t) = _ at hi
  change A.exposure i - _ ≤ _ at err
  linarith

/-- Maximum uniform incoming demand served by a unit-capacity bipartite flow.
Self flow is excluded from demand, since a root's own action gives it no additive benefit. -/
noncomputable def unitInflow (G : Network n) :=
  sSup {r : ℝ | ∃ w : Fin n → Fin n → ℝ, (∀ x j, 0 ≤ w x j) ∧
    (∀ x, ∑ j, w x j ≤ 1) ∧ (∀ x j, 0 < w x j → G x j) ∧
    ∀ i, r ≤ ∑ x ∈ univ.erase i, w x i}

/-- A one-step flow gives the small-budget coefficient, with an error uniform
over all supported policies and all budgets in the open unit interval. -/
theorem small_budget_flow_bounds [Nonempty (Fin n)] (G : Network n) (hp : 0 < p) (hp' : p < 1) :
    p*unitInflow G ≤ graphPrice G p ∧ graphPrice G p ≤ p*unitInflow G + (n-1 : ℕ)*p^2 := by
  let X := {r : ℝ | ∃ w : Fin n → Fin n → ℝ, (∀ x j, 0 ≤ w x j) ∧
    (∀ x, ∑ j, w x j ≤ 1) ∧ (∀ x j, 0 < w x j → G x j) ∧
    ∀ i, r ≤ ∑ x ∈ univ.erase i, w x i}
  have hzero : 0 ∈ X := ⟨0, by simp, by simp, by simp, by simp⟩
  have hX : BddAbove X := by
    refine ⟨n, fun r ⟨w, hw, hs, _, hc⟩ ↦ ?_⟩
    let i : Fin n := Classical.choice inferInstance
    calc r ≤ _ := hc i
         _ ≤ ∑ _ : Fin n, (1:ℝ) := (sum_le_univ_sum_of_nonneg (fun x ↦ hw x i)).trans
           (sum_le_sum fun x _ ↦ (single_le_sum (fun j _ ↦ hw x j) (mem_univ i)).trans (hs x))
         _ = _ := by simp
  have he (Q : Routing (Fin n) p) (i x : Fin n) (hx : x ≠ i) :
      Q.firstHit x i - Q.weight x i ∈ Set.Icc 0 (p^2) := by
    simpa [Routing.hitBy, Routing.hitStep, hx, mul_ite] using Q.hit_by_error 1 x i
  obtain ⟨A,hA,hval,hm⟩ := Routing.graph_value_attained G hp hp' _ Routing.continuous_least_exposure
  constructor
  · rw [mul_comm, ← le_div_iff₀ hp]
    refine csSup_le ⟨0,hzero⟩ ?_
    rintro r ⟨w,hw,hs,hG,hc⟩
    let Q : Routing (Fin n) p := {
      weight := fun x j ↦ p*w x j
      nonneg := fun x j ↦ mul_nonneg hp.le (hw x j)
      row_le := fun x ↦ by simpa only [← mul_sum, mul_one] using
        (mul_le_mul_of_nonneg_left (hs x) hp.le)
      positive := hp
      lt_one := hp' }
    apply (le_div_iff₀ hp).mpr
    apply le_trans _ (hm Q (fun x j hj ↦ hG x j ((mul_pos_iff_of_pos_left hp).mp hj)))
    refine le_inf' univ_nonempty _ fun i _ ↦ ?_
    calc
      r*p ≤ p*(∑ x ∈ univ.erase i, w x i) := by
        simpa only [mul_comm r p] using mul_le_mul_of_nonneg_left (hc i) hp.le
      _ ≤ _ := by
        rw [mul_sum]
        exact sum_le_sum fun x hx ↦ sub_nonneg.mp (he Q i x (ne_of_mem_erase hx)).1
  · let r := (graphPrice G p - (n-1 : ℕ)*p^2)/p
    have hr : r ∈ X := by
      refine ⟨fun x j ↦ A.weight x j/p, fun x j ↦ div_nonneg (A.nonneg ..) hp.le,
        fun x ↦ ?_, fun x j h ↦ hA x j ((div_pos_iff_of_pos_right hp).mp h), fun i ↦ ?_⟩
      · rw [← sum_div, div_le_one hp]; exact A.row_le x
      · rw [← sum_div]
        apply (div_le_div_iff_of_pos_right hp).mpr
        have ht := sum_le_sum (s := univ.erase i) fun x hx ↦ (he A i x (ne_of_mem_erase hx)).2
        simp only [sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ i), card_univ,
          Fintype.card_fin, nsmul_eq_mul] at ht
        have hg : graphPrice G p ≤ A.exposure i := hval.trans_le (inf'_le _ (mem_univ i))
        unfold Routing.exposure at hg
        linarith
    have h : r ≤ unitInflow G := le_csSup hX hr
    have ht := (div_le_iff₀ hp).mp h
    linarith

/-- The normalized graph price tends to the unit-capacity flow value as p decreases to zero. -/
theorem graph_price_small_budget_limit [Nonempty (Fin n)] (G : Network n) :
    Filter.Tendsto (fun p ↦ graphPrice G p / p) (nhdsWithin 0 (Set.Ioi 0)) (nhds (unitInflow G)) := by
  have hi : Filter.Tendsto (fun p : ℝ ↦ unitInflow G + (n-1 : ℕ)*p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (unitInflow G)) := by
    simpa using (show ContinuousAt (fun p : ℝ ↦ unitInflow G + (n-1 : ℕ)*p) 0 by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin 0 (Set.Ioi (0:ℝ)) ≤ nhds 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  all_goals
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono
      nhdsWithin_le_nhds] with p hp hp'
    have hp₀ : 0 < p := hp
    obtain ⟨h₀,h₁⟩ := small_budget_flow_bounds G hp₀ hp'
  · exact (le_div_iff₀ hp₀).mpr (by linarith)
  · exact (div_le_iff₀ hp₀).mpr (by linarith)

end ProgramEquilibrium
