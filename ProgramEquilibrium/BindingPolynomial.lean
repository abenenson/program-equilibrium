module

public import ProgramEquilibrium.GraphBenefitPrice

/-! # Binding rates for a column with positive first hits

Binomial moments diagonalize independent thinning. This identifies the normalized
loss curves that monotone count benefits can realize, up to an additive constant.
-/

@[expose] public section
namespace ProgramEquilibrium
open Finset

private def binom (d k : ℕ) : ℝ := k.choose d

private theorem binom_increment (d : ℕ) : increment (binom (d+1)) = binom d := by
  funext k
  simp [increment, binom, Nat.choose_succ_succ']

private theorem mean_const (xs : List ℝ) (v : ℝ) (k : ℕ) :
    countMean xs (fun _ ↦ v) k = v := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [countMean, ih]; ring

private theorem thin_step (x : ℝ) (xs : List ℝ) (l : ℕ → ℝ) (s : ℝ) :
    thinnedLoss (x::xs) l 0 s =
      thinnedLoss xs l 0 s + s*x*thinnedLoss xs (increment l) 0 s := by
  simp only [thinnedLoss, List.map_cons, countMean, count_mean_increment]
  ring

/-- The binomial moment of degree d scales exactly as the d-th power of the thinning rate. -/
theorem thinned_binomial_moment (xs : List ℝ) (d : ℕ) (s : ℝ) :
    thinnedLoss xs (fun k ↦ (k.choose d : ℝ)) 0 s =
      s^d * countMean xs (fun k ↦ (k.choose d : ℝ)) 0 := by
  change thinnedLoss xs (binom d) 0 s = s^d * countMean xs (binom d) 0
  induction xs generalizing d with
  | nil => cases d <;> simp [thinnedLoss, countMean, binom]
  | cons x xs ih =>
    cases d with
    | zero =>
      have h₀ : binom 0 = fun _ ↦ (1 : ℝ) := by funext k; simp [binom]
      simp [h₀, thinnedLoss, mean_const]
    | succ d =>
      rw [← thinned_loss_one (x::xs), thin_step, thin_step, binom_increment,
        ih (d+1), ih d, thinned_loss_one, thinned_loss_one, pow_succ]
      ring

private theorem moment_nonneg (xs : List ℝ) (hx : ∀ x ∈ xs, x ∈ Set.Icc 0 1) (d k : ℕ) :
    0 ≤ countMean xs (binom d) k := by
  induction xs generalizing k with
  | nil => exact Nat.cast_nonneg _
  | cons x xs ih =>
    have h := hx x List.mem_cons_self
    have ht := fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (ih ht k))
      (mul_nonneg h.1 (ih ht (k+1)))

private theorem moment_pos (xs : List ℝ) (hx : ∀ x ∈ xs, x ∈ Set.Ioc 0 1)
    (d k : ℕ) (hd : d ≤ k+xs.length) : 0 < countMean xs (binom d) k := by
  induction xs generalizing k with
  | nil => exact Nat.cast_pos.mpr (Nat.choose_pos (by simpa using hd))
  | cons x xs ih =>
    have h := hx x List.mem_cons_self
    have ht := fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.2)
      (moment_nonneg _ (fun y hy ↦ ⟨(ht y hy).1.le, (ht y hy).2⟩) _ _))
      (mul_pos h.1 (ih ht (k+1) (by simp only [List.length_cons] at hd; omega)))

private theorem mean_linear {ι : Type*} (t : Finset ι) (w : ι → ℝ) (f : ι → ℕ → ℝ)
    (xs : List ℝ) (k : ℕ) :
    countMean xs (fun j ↦ ∑ d ∈ t, w d * f d j) k =
      ∑ d ∈ t, w d * countMean xs (f d) k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [countMean, ih, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring

private theorem mean_congr (xs : List ℝ) (f g : ℕ → ℝ) (k : ℕ)
    (he : ∀ j, k ≤ j → j ≤ k+xs.length → f j = g j) :
    countMean xs f k = countMean xs g k := by
  induction xs generalizing k with
  | nil => exact he k le_rfl (by simp)
  | cons x xs ih =>
    simp only [countMean]
    rw [ih k (fun j hj hj' ↦ he j hj (by simp; omega)),
      ih (k+1) (fun j hj hj' ↦ he j (by omega) (by simp; omega))]

private theorem mean_add (xs : List ℝ) (f g : ℕ → ℝ) (k : ℕ) :
    countMean xs (fun j ↦ f j + g j) k = countMean xs f k + countMean xs g k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [countMean, ih]; ring

private theorem mean_scale (xs : List ℝ) (C : ℝ) (f : ℕ → ℝ) (k : ℕ) :
    countMean xs (fun j ↦ C * f j) k = C * countMean xs f k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [countMean, ih]; ring

/-- On any positive column, every polynomial of degree below the number of peers
is a normalized incentive curve up to a constant. The realizing count loss is monotone. -/
theorem exists_monotone_polynomial_loss (xs : List ℝ) (hx : ∀ x ∈ xs, x ∈ Set.Ioc 0 1)
    (a : ℕ → ℝ) : ∃ l : ℕ → ℝ, ∃ C : ℝ, Monotone l ∧ l 0 = 0 ∧ ∀ s : ℝ,
      thinnedLoss xs l 0 s = s * (C + ∑ j ∈ range xs.length, a j * s^j) := by
  let w (j : ℕ) := a j / countMean xs (binom (j+1)) 0
  let raw (k : ℕ) := ∑ j ∈ range xs.length, w j * binom (j+1) k
  let B := ∑ k ∈ range xs.length, |raw (k+1) - raw k|
  have hB : 0 ≤ B := sum_nonneg fun _ _ ↦ abs_nonneg _
  let l (k : ℕ) := raw (min k xs.length) + B*k
  refine ⟨l, B * countMean xs (binom 1) 0, monotone_nat_of_le_succ (fun k ↦ ?_), ?_, ?_⟩
  · dsimp only [l]
    by_cases hk : k < xs.length
    · rw [min_eq_left hk.le, min_eq_left (by omega : k+1 ≤ xs.length)]
      have hb := single_le_sum (f := fun j ↦ |raw (j+1) - raw j|)
        (fun j _ ↦ abs_nonneg _) (mem_range.mpr hk)
      have hl := neg_abs_le (raw (k+1) - raw k)
      push_cast
      dsimp only [B] at *
      linarith
    · rw [min_eq_right (by omega : xs.length ≤ k), min_eq_right (by omega : xs.length ≤ k+1)]
      push_cast
      linarith
  · simp [l, raw, binom]
  · intro s
    let ys := xs.map (s * ·)
    have he : countMean ys l 0 = countMean ys (fun k ↦ raw k + B * binom 1 k) 0 :=
      mean_congr ys _ _ _ fun j _ hj ↦ by
        have hlen : j ≤ xs.length := by simpa [ys] using hj
        simp [l, min_eq_left hlen, binom]
    change countMean ys l 0 = _
    rw [he, mean_add, mean_scale]
    unfold raw
    rw [mean_linear]
    have hm (d : ℕ) : countMean ys (binom d) 0 = s^d * countMean xs (binom d) 0 :=
      thinned_binomial_moment xs d s
    rw [hm 1, pow_one, mul_add, mul_sum, add_comm]
    congr 1
    · ring
    · apply sum_congr rfl
      intro j hj
      rw [hm, pow_succ]
      dsimp only [w]
      have hpos := moment_pos xs hx (j+1) 0 (by have := mem_range.mp hj; omega)
      field_simp [hpos.ne']

end ProgramEquilibrium
