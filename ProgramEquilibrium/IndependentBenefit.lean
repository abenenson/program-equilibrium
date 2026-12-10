module

public import ProgramEquilibrium.Unanimity

/-! # Expected benefits of independent contribution indicators -/

@[expose] public section
namespace ProgramEquilibrium
open Finset

variable {V : Type*} [DecidableEq V]

/-- Expected value of a function of the missing contributors in a list of independent roots.
The two summands condition on the next root contributing or failing to contribute. -/
noncomputable def missingMean (q : V → ℝ) : List V → (Finset V → ℝ) → ℝ
  | [], f => f ∅
  | x :: xs, f => (1 - q x) * missingMean q xs f +
      q x * missingMean q xs (fun s ↦ f (insert x s))

theorem missing_mean_const (q : V → ℝ) (xs : List V) (v : ℝ) :
    missingMean q xs (fun _ ↦ v) = v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [missingMean, ih]; ring

theorem missing_mean_mono {q : V → ℝ} (hq : ∀ x, q x ∈ Set.Icc 0 1) (xs : List V)
    {f g : Finset V → ℝ} (h : ∀ s, f s ≤ g s) : missingMean q xs f ≤ missingMean q xs g := by
  induction xs generalizing f g with
  | nil => exact h _
  | cons x xs ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr (hq x).2))
      (mul_le_mul_of_nonneg_left (ih fun s ↦ h (insert x s)) (hq x).1)

theorem missing_mean_zero (xs : List V) (f : Finset V → ℝ) :
    missingMean (fun _ ↦ 0) xs f = f ∅ := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [missingMean, ih]

/-- A bounded loss that vanishes with no failures costs at most the sum of failure probabilities. -/
theorem missing_mean_le_linear {q : V → ℝ} (hq : ∀ x, q x ∈ Set.Icc 0 1) {ε : ℝ}
    (he : 0 ≤ ε) (hε : ∀ x, q x ≤ ε) (xs : List V) (f : Finset V → ℝ)
    (hf : ∀ s, f s ≤ 1) (hz : f ∅ = 0) : missingMean q xs f ≤ xs.length * ε := by
  induction xs with
  | nil => simp [missingMean, hz]
  | cons x xs ih =>
    have hb := (missing_mean_mono hq xs (fun s ↦ hf (insert x s))).trans_eq
      (missing_mean_const q xs 1)
    simp only [missingMean, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ (1-q x) * (xs.length * ε) + q x * 1 := by gcongr <;> grind
      _ ≤ _ := by nlinarith [mul_nonneg (hq x).1 (mul_nonneg (Nat.cast_nonneg xs.length) he), hε x]

/-- A bounded loss requiring at least two failures costs at most one ε² per unordered pair. -/
theorem missing_mean_le_quadratic {q : V → ℝ} (hq : ∀ x, q x ∈ Set.Icc 0 1) {ε : ℝ}
    (he : 0 ≤ ε) (hε : ∀ x, q x ≤ ε) (xs : List V) (f : Finset V → ℝ)
    (hf : ∀ s, f s ≤ 1) (hz : f ∅ = 0) (hs : ∀ x, f {x} = 0) :
    missingMean q xs f ≤ xs.length.choose 2 * ε^2 := by
  induction xs with
  | nil => simp [missingMean, hz]
  | cons x xs ih =>
    have hb := missing_mean_le_linear hq he hε xs (fun s ↦ f (insert x s))
      (fun s ↦ hf _) (by simpa using hs x)
    simp only [missingMean, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.cast_add]
    calc
      _ ≤ 1 * (xs.length.choose 2 * ε^2) + ε * (xs.length * ε) := by
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hq x).2)).trans
            (mul_le_mul_of_nonneg_right (by linarith [(hq x).1]) (by positivity))
        · exact (mul_le_mul_of_nonneg_left hb (hq x).1).trans
            (mul_le_mul_of_nonneg_right (hε x) (by positivity))
      _ = _ := by ring

end ProgramEquilibrium
