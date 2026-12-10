module

public import ProgramEquilibrium.SetBenefit

/-! # The additive graph price as the direct-call budget approaches one -/

@[expose] public section
namespace ProgramEquilibrium
open Finset Filter
open scoped Topology
variable {n : ℕ} [Nonempty (Fin n)]

omit [Nonempty (Fin n)] in
private theorem stochastic_support (G : Network n) (hn : 2 ≤ n)
    (hG : ∀ x y, Relation.ReflTransGen G x y) :
    ∃ w : Fin n → Fin n → ℝ, (∀ x j, 0 ≤ w x j) ∧
      (∀ x, ∑ j, w x j = 1) ∧ ∀ x j, 0 < w x j ↔ G x j := by
  classical
  let s (x) := univ.filter (G x)
  have hne (x) : (s x).Nonempty := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨j,hj,_⟩ := (hG x y).cases_head.resolve_left hy.symm
    exact ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hc (x) : 0 < ((s x).card:ℝ) := by exact_mod_cast card_pos.mpr (hne x)
  refine ⟨fun x j ↦ if j ∈ s x then 1 / ((s x).card:ℝ) else 0, fun x j ↦ ?_,fun x ↦ ?_,fun x j ↦ ?_⟩
  · dsimp only; split <;> positivity
  · simp [sum_ite_mem, (hc x).ne']
  · by_cases hj : G x j
    · simpa [s,hj] using hc x
    · simp [s,hj]

private def scaleRows (w : Fin n → Fin n → ℝ) (hw : ∀ x j, 0 ≤ w x j)
    (hr : ∀ x, ∑ j, w x j = 1) (p : ℝ) (hp : 0 < p) (hp' : p < 1) : Routing (Fin n) p where
  weight x j := p*w x j
  row_le x := by rw [← mul_sum, hr, mul_one]
  nonneg x j := mul_nonneg hp.le (hw x j)
  positive := hp
  lt_one := hp'

/-- A strongly connected graph has a linear upper bound on its price shortfall near budget one. -/
theorem patient_price_lower (G : Network n) (hn : 2 ≤ n)
    (hG : ∀ x y, Relation.ReflTransGen G x y) :
    ∃ K : ℝ, ∀ p : ℝ, 3/4 ≤ p → p < 1 →
      (n-1 : ℕ)*(1-K*(1-p)) ≤ graphPrice G p := by
  classical
  obtain ⟨w,hw,hr,hpos⟩ := stochastic_support G hn hG
  let B := scaleRows w hw hr (1/2) (by norm_num) (by norm_num)
  have hb (x i) : 0 < B.firstHit x i := (B.first_hit_pos_iff_reachable x i).mpr
    (Relation.ReflTransGen.mono (fun j k hjk ↦ mul_pos (by norm_num : (0:ℝ)<1/2)
      ((hpos j k).mpr hjk)) x i (hG x i))
  obtain ⟨z,hz⟩ := Finite.exists_min (fun z : Fin n × Fin n ↦ B.firstHit z.1 z.2)
  let δ := B.firstHit z.1 z.2
  have hd : 0 < δ := hb ..
  let K := 2/δ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKδ : K*δ = 2 := div_mul_cancel₀ _ hd.ne'
  refine ⟨K,fun p hp hp' ↦ ?_⟩
  let A := scaleRows w hw hr p (by linarith) hp'
  obtain ⟨_,_,_,hopt⟩ := Routing.graph_value_attained G A.positive hp' _ Routing.continuous_least_exposure
  apply le_trans _ (hopt A fun x j h ↦ (hpos x j).mp (pos_of_mul_pos_right h A.positive.le))
  apply le_inf' univ_nonempty
  intro i _
  have lower (x) : 1-K*(1-p) ≤ A.firstHit x i := by
    let u (y) := 1-K*(1-p)*(1-B.firstHit y i)
    apply le_trans _ (A.subsolution_le i u (by simp [u]) ?_ x)
    · dsimp [u]; nlinarith only [mul_nonneg (mul_nonneg hK (sub_nonneg.mpr hp'.le)) (hb x i).le]
    intro y hy
    have he : ∑ j, w y j * B.firstHit j i = 2*B.firstHit y i := by
      conv_rhs => rw [B.first_hit_of_ne hy]
      simp only [B,scaleRows,mul_assoc,← mul_sum]; ring
    have hsum : ∑ j, A.weight y j * u j =
        p*(1-K*(1-p))+p*K*(1-p)*(2*B.firstHit y i) := by
      simp only [A,scaleRows,u]
      simp_rw [show ∀ j, p*w y j*(1-K*(1-p)*(1-B.firstHit j i)) =
        p*(1-K*(1-p))*w y j + (p*K*(1-p))*(w y j*B.firstHit j i) by intro; ring]
      rw [sum_add_distrib,← mul_sum,← mul_sum,hr,he,mul_one]
    rw [hsum]
    have hH : 2 ≤ K*B.firstHit y i := hKδ.ge.trans (mul_le_mul_of_nonneg_left (hz (y,i)) hK)
    have hcoef : 1 ≤ K*(1-p)+(2*p-1)*(K*B.firstHit y i) := by
      nlinarith only [mul_nonneg hK (sub_nonneg.mpr hp'.le),
        mul_le_mul_of_nonneg_left hH (show 0 ≤ 2*p-1 by linarith), hp]
    dsimp [u]
    nlinarith only [mul_le_mul_of_nonneg_left hcoef (sub_nonneg.mpr hp'.le)]
  simpa only [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul]
    using sum_le_sum (s := univ.erase i) (fun x _ ↦ lower x)

/-- The full efficiency ceiling is approached exactly on strongly connected graphs.
The limit concerns budgets strictly below one. -/
theorem patient_price_iff (G : Network n) (hn : 2 ≤ n) :
    Tendsto (graphPrice G) (𝓝[<] (1:ℝ)) (𝓝 ((n-1 : ℕ):ℝ)) ↔
      ∀ x y, Relation.ReflTransGen G x y := by
  have hd : ∀ᶠ p : ℝ in 𝓝[<] 1, 3/4 < p ∧ p < 1 :=
    (eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin
  have ht : Tendsto (threshold n) (𝓝[<] 1) (𝓝 ((n-1 : ℕ):ℝ)) := by
    have h : Continuous (threshold n) := by unfold threshold; fun_prop
    simpa [threshold] using h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Set.Iio 1))
  constructor
  · intro h
    by_contra hG
    have hb : ∀ᶠ p : ℝ in 𝓝[<] 1, graphPrice G p ≤ threshold n p - p^(n-1) := by
      filter_upwards [hd] with p hp
      obtain ⟨A,hA,he,_⟩ := Routing.graph_value_attained G (by linarith [hp.1]) hp.2 _ Routing.continuous_least_exposure
      exact A.price_le_of_not_strongly_connected hA hG fun i ↦ he.trans_le (inf'_le _ (mem_univ i))
    have hh := le_of_tendsto_of_tendsto h (ht.sub ((tendsto_id.mono_left nhdsWithin_le_nhds).pow (n-1))) hb
    simp only [one_pow] at hh; linarith
  · intro hG
    obtain ⟨K,hK⟩ := patient_price_lower G hn hG
    have hl : Continuous (fun p : ℝ ↦ ((n-1:ℕ):ℝ)*(1-K*(1-p))) := by fun_prop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun p : ℝ ↦ ((n-1:ℕ):ℝ)*(1-K*(1-p))) ?_ ht ?_ ?_
    · simpa using hl.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (1:ℝ)) (s := Set.Iio 1))
    · filter_upwards [hd] with p hp using hK p hp.1.le hp.2
    · filter_upwards [hd] with p hp using (adaptive_graph_bounds (G := G) hn (by linarith [hp.1]) hp.2).1

end ProgramEquilibrium
