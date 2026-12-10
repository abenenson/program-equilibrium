module

public import ProgramEquilibrium.SymmetricBenefit
public import Mathlib.Analysis.Convex.Deriv

/-! # Independent thinning of missing contributors

The derivative at zero counts pivotal single failures. Increasing marginal losses
give a convex loss curve, and decreasing marginal losses give a concave one.
-/

@[expose] public section
namespace ProgramEquilibrium
open Set Filter
open scoped Topology

/-- Increment in loss when one more contributor goes missing. -/
def increment (l : ℕ → ℝ) (k : ℕ) := l (k+1) - l k

/-- Mean loss when each independent failure probability is multiplied by s. -/
noncomputable def thinnedLoss (h : List ℝ) (l : ℕ → ℝ) (k : ℕ) (s : ℝ) :=
  countMean (h.map (s * ·)) l k

@[simp] theorem thinned_loss_zero (h : List ℝ) (l : ℕ → ℝ) (k : ℕ) :
    thinnedLoss h l k 0 = l k := by
  induction h with
  | nil => rfl
  | cons x xs ih => simpa [thinnedLoss, countMean] using ih

@[simp] theorem thinned_loss_one (h : List ℝ) (l : ℕ → ℝ) (k : ℕ) :
    thinnedLoss h l k 1 = countMean h l k := by simp [thinnedLoss]

theorem thinned_loss_deriv_zero (h : List ℝ) (l : ℕ → ℝ) (k : ℕ) :
    HasDerivAt (thinnedLoss h l k) (increment l k * h.sum) 0 := by
  induction h generalizing k with
  | nil =>
    simp only [List.sum_nil, mul_zero]
    change HasDerivAt (fun _ : ℝ ↦ l k) 0 0
    exact hasDerivAt_const ..
  | cons x xs ih =>
    have hd := (hasDerivAt_id (0 : ℝ)).mul_const x
    have hm := (((hasDerivAt_const 0 (1 : ℝ)).sub hd).mul (ih k)).add (hd.mul (ih (k+1)))
    convert hm using 1
    · rfl
    · simp [increment]; ring

/-- The right derivative bounds every price sustainable against all rare Bernoulli defections. -/
theorem le_marginal_of_thinned_loss {h : List ℝ} {l : ℕ → ℝ} (hz : l 0 = 0) {v : ℝ}
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, v*s ≤ thinnedLoss h l 0 s) :
    v ≤ increment l 0 * h.sum := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (thinned_loss_deriv_zero h l 0).tendsto_slope_zero_right
  filter_upwards [(self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0),
    (eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds]
    with s hs hs'
  have hpos : 0 < s := hs
  simp only [zero_add, thinned_loss_zero, hz, sub_zero, smul_eq_mul]
  simpa [← div_eq_inv_mul] using (le_div_iff₀ hpos).mpr (hv s ⟨hpos.le,hs'.le⟩)

private theorem countMean_shift {h : List ℝ} (hh : ∀ x ∈ h, x ∈ Icc 0 1) {l : ℕ → ℝ} {k : ℕ}
    (hl : ∀ j, k ≤ j → j ≤ k+h.length → l j ≤ l (j+1)) :
    countMean h l k ≤ countMean h l (k+1) := by
  induction h generalizing k with
  | nil => exact hl k le_rfl (by simp)
  | cons x xs ih =>
    have hx := hh x List.mem_cons_self
    have ht := fun y hy ↦ hh y (List.mem_cons_of_mem _ hy)
    exact add_le_add (mul_le_mul_of_nonneg_left
      (ih ht (fun j hj hj' ↦ hl j hj (by simp; omega))) (sub_nonneg.mpr hx.2))
      (mul_le_mul_of_nonneg_left (ih ht (fun j hj hj' ↦ hl j (by omega) (by simp; omega))) hx.1)

/-- Increasing each failure probability raises the expected value of a nondecreasing loss. -/
theorem count_mean_mono_prob {V : Type*} (xs : List V) {q r : V → ℝ} {l : ℕ → ℝ} {k : ℕ}
    (hq : ∀ x ∈ xs, 0 ≤ q x) (hr : ∀ x ∈ xs, r x ≤ 1) (hqr : ∀ x ∈ xs, q x ≤ r x)
    (hl : ∀ j, k ≤ j → j < k+xs.length → l j ≤ l (j+1)) :
    countMean (xs.map q) l k ≤ countMean (xs.map r) l k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    have ht (j : ℕ) := ih (k := j) (fun y hy ↦ hq y (List.mem_cons_of_mem _ hy))
      (fun y hy ↦ hr y (List.mem_cons_of_mem _ hy)) (fun y hy ↦ hqr y (List.mem_cons_of_mem _ hy))
    have hx := hq x List.mem_cons_self
    have hy := hr x List.mem_cons_self
    have hxy := hqr x List.mem_cons_self
    have h₀ := ht k (fun j hj hj' ↦ hl j hj (by simp; omega))
    have h₁ := ht (k+1) (fun j hj hj' ↦ hl j (by omega) (by simp; omega))
    have hshift : countMean (xs.map r) l k ≤ countMean (xs.map r) l (k+1) := by
      apply countMean_shift
      · intro a ha
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
        have h := List.mem_cons_of_mem x hz
        exact ⟨(hq z h).trans (hqr z h), hr z h⟩
      · intro j hj hj'
        simp only [List.length_map] at hj'
        exact hl j hj (by simp; omega)
    apply (add_le_add (mul_le_mul_of_nonneg_left h₀ (by linarith : 0 ≤ 1-q x))
      (mul_le_mul_of_nonneg_left h₁ hx)).trans
    change _ ≤ (1-r x)*_ + r x*_
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hshift)]

theorem count_mean_increment (h : List ℝ) (l : ℕ → ℝ) (k : ℕ) :
    countMean h (increment l) k = countMean h l (k+1) - countMean h l k := by
  induction h generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [countMean, ih]; ring

/-- Convexity on the thinning interval requires increasing increments only on reachable counts. -/
theorem convex_on_thinned_loss {h : List ℝ} (hh : ∀ u ∈ h, u ∈ Icc 0 1) {l : ℕ → ℝ} {k : ℕ}
    (hl : ∀ j, k ≤ j → j+1 < k+h.length → increment l j ≤ increment l (j+1)) :
    ConvexOn ℝ (Icc 0 1) (thinnedLoss h l k) := by
  induction h generalizing k with
  | nil => exact convexOn_const _ (convex_Icc ..)
  | cons u us ih =>
    have hu := hh u List.mem_cons_self
    have ht (j : ℕ) := ih (k := j) (fun y hy ↦ hh y (List.mem_cons_of_mem _ hy))
    have h₀ := ht k (fun j hj hj' ↦ hl j hj (by simp; omega))
    have h₁ := ht (k+1) (fun j hj hj' ↦ hl j (by omega) (by simp; omega))
    have hmono : MonotoneOn (thinnedLoss us (increment l) k) (Icc 0 1) := by
      intro x hx y hy hxy
      apply count_mean_mono_prob us (fun z hz ↦ mul_nonneg hx.1 (hh z (List.mem_cons_of_mem _ hz)).1)
        (fun z hz ↦ (mul_le_of_le_one_left (hh z (List.mem_cons_of_mem _ hz)).1 hy.2).trans
          (hh z (List.mem_cons_of_mem _ hz)).2)
        (fun z hz ↦ mul_le_mul_of_nonneg_right hxy (hh z (List.mem_cons_of_mem _ hz)).1)
      exact fun j hj hj' ↦ hl j hj (by simp; omega)
    refine ⟨convex_Icc .., fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcov : 0 ≤ (y-x)*(thinnedLoss us (increment l) k y - thinnedLoss us (increment l) k x) :=
      (le_total x y).elim (fun h ↦ mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hmono hx hy h)))
        (fun h ↦ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hmono hy hx h)))
    have hz := (convex_Icc (0:ℝ) 1) hx hy ha hb hab
    simp only [smul_eq_mul] at hz ⊢
    let z := a*x+b*y
    have hzu : z*u ∈ Icc 0 1 := ⟨mul_nonneg hz.1 hu.1,
      (mul_le_of_le_one_left hu.1 hz.2).trans hu.2⟩
    have he := add_le_add (mul_le_mul_of_nonneg_left (h₀.2 hx hy ha hb hab) (sub_nonneg.mpr hzu.2))
      (mul_le_mul_of_nonneg_left (h₁.2 hx hy ha hb hab) hzu.1)
    apply he.trans
    simp only [smul_eq_mul, thinnedLoss, List.map_cons, countMean] at *
    simp only [count_mean_increment] at hcov
    dsimp only [z]
    have h := mul_nonneg (mul_nonneg (mul_nonneg ha hb) hu.1) hcov
    rw [show b = 1-a by linarith] at h ⊢
    linarith only [h]

private theorem countMean_neg (h : List ℝ) (l : ℕ → ℝ) (k : ℕ) :
    countMean h (-l) k = -countMean h l k := by
  induction h generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [countMean, ih]; ring

/-- Decreasing marginal losses make the loss concave in the common defection probability. -/
theorem concave_on_thinned_loss {h : List ℝ} (hh : ∀ u ∈ h, u ∈ Icc 0 1) {l : ℕ → ℝ} {k : ℕ}
    (hl : ∀ j, k ≤ j → j+1 < k+h.length → increment l (j+1) ≤ increment l j) :
    ConcaveOn ℝ (Icc 0 1) (thinnedLoss h l k) := by
  have hn : thinnedLoss h (-l) k = -(thinnedLoss h l k) :=
    funext fun s ↦ countMean_neg _ _ _
  have hc := convex_on_thinned_loss hh (l := -l) (k := k) fun j hj hj' ↦ by
    have hi := hl j hj hj'
    simp only [increment, Pi.neg_apply] at *
    linarith
  simpa only [hn, neg_neg] using hc.neg

theorem thinned_loss_ge_tangent {h : List ℝ} {l : ℕ → ℝ} (hz : l 0 = 0)
    (hc : ConvexOn ℝ (Icc 0 1) (thinnedLoss h l 0)) {s : ℝ} (hs : s ∈ Icc 0 1) :
    increment l 0 * h.sum * s ≤ thinnedLoss h l 0 s := by
  rcases eq_or_lt_of_le hs.1 with rfl | hpos
  · simp [hz]
  have ht := hc.le_slope_of_hasDerivAt (left_mem_Icc.mpr zero_le_one) hs hpos
    (thinned_loss_deriv_zero h l 0)
  apply (le_div_iff₀ hpos).mp
  simpa [slope_def_field, hz] using ht

theorem thinned_loss_ge_chord {h : List ℝ} {l : ℕ → ℝ} (hz : l 0 = 0)
    (hc : ConcaveOn ℝ (Icc 0 1) (thinnedLoss h l 0)) {s : ℝ} (hs : s ∈ Icc 0 1) :
    countMean h l 0 * s ≤ thinnedLoss h l 0 s := by
  have ht := hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  simpa [smul_eq_mul, hz, mul_comm] using ht

end ProgramEquilibrium
