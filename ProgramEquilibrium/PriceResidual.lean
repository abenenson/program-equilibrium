module

public import ProgramEquilibrium.FourPrices
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # First-hit equations as row-multilinear price inequalities -/

@[expose] public section
namespace ProgramEquilibrium.FourCensus
open Finset Matrix
abbrev V := Fin 4
abbrev Rows (R : Type) := V → V → R

/-- System for the full first-hit column, with the target row replaced by its boundary equation. -/
def system {R : Type} [Ring R] (W : Rows R) (i : V) : Matrix V V R := fun x j ↦
  (if x = j then 1 else 0) - (if x = i then 0 else W x j)

def rhs {R : Type} [Zero R] [One R] (i x : V) : R := if x = i then 1 else 0

/-- Explicit expansion used for the exact rational corner checks. -/
def det3 {R : Type} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
  A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

def det4 {R : Type} [CommRing R] (A : Matrix V V R) :=
  ∑ j : V, (-1 : R)^j.val * A 0 j * det3 (A.submatrix Fin.succ j.succAbove)

theorem det4_eq {R : Type} [CommRing R] (A : Matrix V V R) : det4 A = A.det := by
  simp only [det4, ← show ∀ B : Matrix (Fin 3) (Fin 3) R, B.det = det3 B from Matrix.det_fin_three,
    ← det_succ_row_zero]

/-- Cramer numerator summed over the other roots, less the proposed price times the denominator. -/
def residual {R : Type} [CommRing R] (W : Rows R) (u : R) (i : V) : R :=
  (∑ x ∈ univ.erase i, det4 ((system W i).updateCol x (rhs i))) - u * det4 (system W i)

theorem residual_eq (Q : Routing V (1/2 : ℝ)) (u : ℝ) (i : V) :
    residual Q.weight u i = (system Q.weight i).det * (Q.exposure i-u) := by
  let A := system Q.weight i
  let H := fun x ↦ Q.firstHit x i
  have hsys : A *ᵥ H = rhs i := by
    funext x
    simp only [mulVec, dotProduct, A, system, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul]
    by_cases hx : x = i
    · simp [hx, H,rhs]
    · simp [hx,H,rhs, Q.first_hit_of_ne hx]
  have hcr (x : V) : det4 (A.updateCol x (rhs i)) = A.det * H x := by
    rw [det4_eq, ← cramer_apply, ← hsys, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul,
      smul_mulVec, one_mulVec]
    rfl
  simp only [residual, ← show A = system Q.weight i from rfl, hcr, det4_eq, ← mul_sum,
    H, Routing.exposure, mul_sub]
  ring

/-- A determinant of independently mixed rows is the mixture of their corner determinants. -/
theorem det_mix (opts : V → Finset V) (w : V → V → ℝ) (row : V → V → V → ℝ) :
    (Matrix.of fun x j ↦ ∑ y ∈ opts x, w x y * row x y j).det =
      ∑ f ∈ Fintype.piFinset opts, (∏ x, w x (f x)) *
        (Matrix.of fun x j ↦ row x (f x) j).det := by
  have exp (M : Matrix V V ℝ) := (Matrix.det_transpose M).symm.trans (Matrix.det_apply' M.transpose)
  simp only [exp, transpose_apply, of_apply]
  simp_rw [prod_univ_sum, Finset.mul_sum, prod_mul_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro σ _
  ring

abbrev Menu (R : Type) := V → V → V → R

def corner {R : Type} (r : Menu R) (f : V → V) : Rows R := fun x ↦ r x (f x)

noncomputable def mixed (opts : V → Finset V) (w : V → V → ℝ) (r : Menu ℝ) : Rows ℝ :=
  fun x j ↦ ∑ y ∈ opts x, w x y * r x y j

def testMatrix (W : Rows ℝ) (i : V) (col : Option V) : Matrix V V ℝ :=
  fun x j ↦ if col = some j then rhs i x else system W i x j

private theorem test_det_mix (opts : V → Finset V) (w : V → V → ℝ)
    (hw : ∀ x, ∑ y ∈ opts x, w x y = 1) (r : Menu ℝ) (i : V) (c : Option V) :
    (testMatrix (mixed opts w r) i c).det = ∑ f ∈ Fintype.piFinset opts,
      (∏ x, w x (f x)) * (testMatrix (corner r f) i c).det := by
  let row := fun x y j ↦ if c = some j then rhs i x else
    ((if x = j then 1 else 0) - if x = i then 0 else r x y j)
  have he : testMatrix (mixed opts w r) i c =
      Matrix.of (fun x j ↦ ∑ y ∈ opts x, w x y * row x y j) := by
    ext x j
    simp only [row, testMatrix, system, mixed, of_apply]
    split_ifs <;> simp [mul_sub, sum_sub_distrib, ← sum_mul, hw]
  rw [he, det_mix]
  rfl

/-- Price residuals interpolate with the same product weights for every target. -/
theorem residual_mix (opts : V → Finset V) (w : V → V → ℝ)
    (hw : ∀ x, ∑ y ∈ opts x, w x y = 1) (r : Menu ℝ) (u : ℝ) (i : V) :
    residual (mixed opts w r) u i = ∑ f ∈ Fintype.piFinset opts,
      (∏ x, w x (f x)) * residual (corner r f) u i := by
  have hn (W : Rows ℝ) : system W i = testMatrix W i none := by ext; simp [testMatrix]
  have hs (W : Rows ℝ) (x : V) :
      (system W i).updateCol x (rhs i) = testMatrix W i (some x) := by
    ext a b
    by_cases he : b = x
    · subst b; simp [testMatrix]
    · simp [testMatrix,he,Ne.symm he]
  simp only [residual, det4_eq, hs]
  simp only [hn, test_det_mix opts w hw r, mul_sub, mul_sum,
    sum_sub_distrib, mul_left_comm (∏ _, _)]
  rw [sum_comm]

theorem system_det_mix (opts : V → Finset V) (w : V → V → ℝ)
    (hw : ∀ x, ∑ y ∈ opts x, w x y = 1) (r : Menu ℝ) (i : V) :
    (system (mixed opts w r) i).det = ∑ f ∈ Fintype.piFinset opts,
      (∏ x, w x (f x)) * (system (corner r f) i).det :=
  test_det_mix opts w hw r i none

end ProgramEquilibrium.FourCensus
