module

public import ProgramEquilibrium.QuantitativeGap

/-! # Additive price bounds from a set with no incoming edges -/

@[expose] public section
namespace ProgramEquilibrium.Routing
open Finset Function
variable {n : ℕ} {G : Network n} {p t : ℝ} (Q : Routing (Fin n) p)

/-- A root outside a set with no incoming edges cannot hit a target inside it. -/
theorem hit_zero_across_cut (s : Finset (Fin n)) (h : ∀ x ∉ s, ∀ y ∈ s, Q.weight x y = 0)
    {i x} (hi : i ∈ s) (hx : x ∉ s) : Q.firstHit x i = 0 := by
  have hz (k : ℕ) (z : Fin n) (hz : z ∉ s) : (Q.hitStep i)^[k] 0 z = 0 := by
    induction k generalizing z with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', hitStep, ite_eq_right (show z ≠ i from fun he ↦ hz (he ▸ hi))]
      apply sum_eq_zero
      intro j _
      by_cases hj : j ∈ s
      · rw [h z hz j hj, zero_mul]
      · rw [ih j hj, mul_zero]
  have he := tendsto_pi_nhds.mp (Q.tendsto_hit_step_iterate i) x
  symm
  simpa only [funext (fun k ↦ hz k x hx), tendsto_const_nhds_iff] using he

/-- Every common exposure lower bound is constrained by the size of an incoming-edge-free set. -/
theorem price_le_of_cut (s : Finset (Fin n)) (hs : s.Nonempty)
    (h : ∀ x ∉ s, ∀ y ∈ s, Q.weight x y = 0) (ht : ∀ i, t ≤ Q.exposure i) :
    t ≤ threshold s.card p := by
  have he (i) (hi : i ∈ s) : Q.exposure i + 1 = ∑ x ∈ s, Q.firstHit x i := by
    rw [exposure, ← Q.first_hit_self i, sum_erase_add _ _ (mem_univ _)]
    exact (sum_subset (subset_univ s) (fun x _ hx ↦ Q.hit_zero_across_cut s h hi hx)).symm
  have hsum := sum_le_sum (s := s) (fun i hi ↦ (add_le_add_left (ht i) 1).trans_eq (he i hi))
  rw [sum_comm] at hsum
  have hu := hsum.trans (sum_le_sum (s := s) fun x _ ↦ Q.coverage_le s x)
  simp only [sum_const, nsmul_eq_mul, geom_eq_threshold_add_one (card_pos.mpr hs)] at hu
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast card_pos.mpr hs : 0 < (s.card : ℝ))).mp
    (by linarith : (s.card : ℝ)*t ≤ s.card * threshold s.card p)

/-- On a graph lacking strong connectivity, at least the final geometric term is lost. -/
theorem price_le_of_not_strongly_connected (hedge : ∀ x y, 0 < Q.weight x y → G x y)
    (hG : ¬ ∀ x y, Relation.ReflTransGen G x y) (ht : ∀ i, t ≤ Q.exposure i) :
    t ≤ threshold n p - p^(n-1) := by
  classical
  push Not at hG
  obtain ⟨u,v,hu⟩ := hG
  let s := univ.filter fun x ↦ Relation.ReflTransGen G x v
  have hs : v ∈ s := mem_filter.mpr ⟨mem_univ _, .refl⟩
  have hproper : s ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun he ↦ hu (by
    have hh : u ∈ s := he ▸ mem_univ u
    exact (mem_filter.mp hh).2)⟩
  have hcut (x) (hx : x ∉ s) (y) (hy : y ∈ s) : Q.weight x y = 0 := by
    by_contra h
    exact hx (mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hy).2).head
      (hedge x y (lt_of_le_of_ne (Q.nonneg ..) (Ne.symm h)))⟩)
  have hc := card_lt_card hproper
  simp only [card_univ, Fintype.card_fin] at hc
  have hpos := card_pos.mpr (show s.Nonempty from ⟨v,hs⟩)
  apply (Q.price_le_of_cut s ⟨v,hs⟩ hcut ht).trans
  unfold threshold
  have he : n-1 = (n-2)+1 := by omega
  rw [he, sum_range_succ]
  simp only [add_sub_cancel_right]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ ↦ pow_nonneg Q.positive.le _)

end ProgramEquilibrium.Routing
