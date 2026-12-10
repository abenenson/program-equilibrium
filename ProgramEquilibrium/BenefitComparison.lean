module

public import ProgramEquilibrium.BenefitPrice
public import Mathlib.Algebra.BigOperators.Module

/-! # Comparing symmetric losses along sorted columns

For nonnegative decreasing marginal losses, the partial derivatives of the
independent-root mean have the same order as the failure probabilities. Abel
summation along a straight segment gives the bound, including a strict total deficit.
-/

@[expose] public section
namespace ProgramEquilibrium
open Finset
variable {V : Type*} [DecidableEq V]

/-- The count mean indexed by a finite set of roots. -/
noncomputable def voterMean (S : Finset V) (z : V → ℝ) (l : ℕ → ℝ) (k : ℕ) :=
  countMean (S.toList.map z) l k

omit [DecidableEq V] in
@[simp] theorem voter_mean_empty (z : V → ℝ) (l : ℕ → ℝ) (k : ℕ) :
    voterMean ∅ z l k = l k := by simp [voterMean, countMean]

theorem voter_mean_insert {x : V} {S : Finset V} (hx : x ∉ S) (z : V → ℝ) (l : ℕ → ℝ) (k : ℕ) :
    voterMean (insert x S) z l k =
      (1-z x)*voterMean S z l k + z x*voterMean S z l (k+1) :=
  count_mean_perm ((toList_insert hx).map z) l k

omit [DecidableEq V] in
private theorem voterMean_increment (S : Finset V) (z : V → ℝ) (l : ℕ → ℝ) (k : ℕ) :
    voterMean S z (increment l) k = voterMean S z l (k+1) - voterMean S z l k :=
  count_mean_increment ..

private theorem voterMean_nonneg {S : Finset V} {z : V → ℝ} (hz : ∀ x ∈ S, z x ∈ Set.Icc 0 1)
    {l : ℕ → ℝ} (hl : ∀ j, 0 ≤ l j) (k : ℕ) : 0 ≤ voterMean S z l k := by
  induction S using Finset.induction_on generalizing k with
  | empty => simpa using hl k
  | insert x S hx ih =>
    have ht := fun y hy ↦ hz y (mem_insert_of_mem hy)
    rw [voter_mean_insert hx]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hz x (mem_insert_self ..)).2) (ih ht k))
      (mul_nonneg (hz x (mem_insert_self ..)).1 (ih ht (k+1)))

private theorem voterMean_anti {S : Finset V} {z : V → ℝ} (hz : ∀ x ∈ S, z x ∈ Set.Icc 0 1)
    {l : ℕ → ℝ} (hl : Antitone l) (k : ℕ) : voterMean S z l (k+1) ≤ voterMean S z l k := by
  induction S using Finset.induction_on generalizing k with
  | empty => simpa using hl (Nat.le_succ k)
  | insert x S hx ih =>
    have ht := fun y hy ↦ hz y (mem_insert_of_mem hy)
    rw [voter_mean_insert hx, voter_mean_insert hx]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ih ht k) (sub_nonneg.mpr (hz x (mem_insert_self ..)).2))
      (mul_le_mul_of_nonneg_left (ih ht (k+1)) (hz x (mem_insert_self ..)).1)

private theorem voterMean_ge_no_failure {S : Finset V} {z : V → ℝ} {p : ℝ} (hp : p ≤ 1)
    (hz : ∀ x ∈ S, z x ∈ Set.Icc 0 p) {l : ℕ → ℝ} (hl : ∀ j, 0 ≤ l j) :
    (1-p)^S.card * l 0 ≤ voterMean S z l 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    have h := hz x (mem_insert_self ..)
    have ht := fun y hy ↦ hz y (mem_insert_of_mem hy)
    have hb := voterMean_nonneg (S := S) (z := z)
      (fun y hy ↦ ⟨(ht y hy).1, (ht y hy).2.trans hp⟩) hl 1
    rw [card_insert_of_notMem hx, pow_succ', mul_assoc, voter_mean_insert hx]
    exact (mul_le_mul (sub_le_sub_left h.2 1) (ih ht)
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hp) _) (hl 0)) (sub_nonneg.mpr (h.2.trans hp))).trans
      (le_add_of_nonneg_right (mul_nonneg h.1 hb))

/-- A positive first increment detects every strict coordinate loss: the other
voters can all succeed with positive probability when their failure rates are below one. -/
theorem eq_of_voter_mean_ge {S : Finset V} {q r : V → ℝ} {p : ℝ} (hp : p < 1)
    (hq : ∀ y ∈ S, 0 ≤ q y) (hr : ∀ y ∈ S, r y ≤ p) (hqr : ∀ y ∈ S, q y ≤ r y)
    {l : ℕ → ℝ} (hl : Monotone l) (hw : 0 < increment l 0)
    (he : voterMean S r l 0 ≤ voterMean S q l 0) {x : V} (hx : x ∈ S) : q x = r x := by
  let D := S.erase x
  have hD {y} (hy : y ∈ D) : y ∈ S := mem_of_mem_erase hy
  have hmono (k) : voterMean D q l k ≤ voterMean D r l k :=
    count_mean_mono_prob D.toList (fun y hy ↦ hq y (hD (mem_toList.mp hy)))
      (fun y hy ↦ (hr y (hD (mem_toList.mp hy))).trans hp.le)
      (fun y hy ↦ hqr y (hD (mem_toList.mp hy))) (fun j _ _ ↦ hl (Nat.le_succ j))
  have deriv := voterMean_ge_no_failure hp.le (S := D) (z := r)
    (fun y hy ↦ ⟨(hq y (hD hy)).trans (hqr y (hD hy)),hr y (hD hy)⟩)
    (fun j ↦ sub_nonneg.mpr (hl (Nat.le_succ j)) : ∀ j, 0 ≤ increment l j)
  change (1-p)^D.card * increment l 0 ≤ voterMean D r (increment l) 0 at deriv
  rw [voterMean_increment] at deriv
  have hpos := (mul_pos (pow_pos (sub_pos.mpr hp) D.card) hw).trans_le deriv
  have hins : insert x D = S := insert_erase hx
  have hnot : x ∉ D := notMem_erase x S
  rw [← hins, voter_mean_insert hnot, voter_mean_insert hnot] at he
  have hmix := he.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hmono 0) (sub_nonneg.mpr ((hqr x hx).trans ((hr x hx).trans hp.le))))
    (mul_le_mul_of_nonneg_left (hmono 1) (hq x hx)))
  exact (hqr x hx).antisymm (le_of_not_gt fun hlt ↦ by
    nlinarith only [hmix, mul_pos (sub_pos.mpr hlt) hpos])

private theorem ordered_marginals {S : Finset V} {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    {z : V → ℝ} (hz : ∀ j ∈ S, z j ∈ Set.Icc 0 1) (hxy : z y ≤ z x)
    {l : ℕ → ℝ} (hl : Antitone (increment l)) :
    voterMean (S.erase y) z (increment l) 0 ≤ voterMean (S.erase x) z (increment l) 0 := by
  by_cases he : x = y
  · subst y; rfl
  let T := (S.erase x).erase y
  have hx' : x ∉ T := by simp [T]
  have hy' : y ∉ T := by simp [T]
  have h₀ : insert x T = S.erase y := by ext i; simp [T]; grind
  have h₁ : insert y T = S.erase x := insert_erase (mem_erase.mpr ⟨Ne.symm he,hy⟩)
  rw [← h₀, ← h₁, voter_mean_insert hx', voter_mean_insert hy']
  have ha := voterMean_anti (S := T) (fun j hj ↦ hz j (mem_of_mem_erase (mem_of_mem_erase hj))) hl 0
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr ha)]

private theorem voterMean_hasDerivAt (S : Finset V) (z : ℝ → V → ℝ) (d : V → ℝ) (t : ℝ)
    (hd : ∀ i, HasDerivAt (fun s ↦ z s i) (d i) t) (l : ℕ → ℝ) (k : ℕ) :
    HasDerivAt (fun s ↦ voterMean S (z s) l k)
      (∑ i ∈ S, voterMean (S.erase i) (z t) (increment l) k * d i) t := by
  induction S using Finset.induction_on generalizing k with
  | empty => simpa using hasDerivAt_const t (l k)
  | insert x S hx ih =>
    simp_rw [voter_mean_insert hx]
    have he := (((hasDerivAt_const t (1:ℝ)).sub (hd x)).mul (ih k)).add
      ((hd x).mul (ih (k+1)))
    convert he using 1
    rw [sum_insert hx, erase_insert hx, voterMean_increment]
    have hs (i) (hi : i ∈ S) : (insert x S).erase i = insert x (S.erase i) := by
      rw [erase_insert_of_ne (Ne.symm (ne_of_mem_of_not_mem hi hx))]
    simp only [Pi.sub_apply]
    rw [mul_sum, mul_sum]
    have hsum := sum_congr (s₁ := S) rfl fun i hi ↦
      congrArg (· * d i) (by rw [hs i hi, voter_mean_insert (show x ∉ S.erase i by simp [hx])] :
        voterMean ((insert x S).erase i) (z t) (increment l) k =
          (1-z t x)*voterMean (S.erase i) (z t) (increment l) k +
            z t x*voterMean (S.erase i) (z t) (increment l) (k+1))
    rw [hsum]
    simp_rw [add_mul, mul_assoc, sum_add_distrib]
    ring

/-- Quantitative comparison of two sorted columns. The loss in total exposure is
valued at the smallest possible single-root marginal along the segment. -/
theorem voter_mean_ge_of_prefix {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : p ≤ 1)
    {h g : ℕ → ℝ} (hh : ∀ j < m, h j ∈ Set.Icc 0 p) (hg : ∀ j < m, g j ∈ Set.Icc 0 p)
    (hhs : ∀ j, j+1 < m → h (j+1) ≤ h j) (hgs : ∀ j, j+1 < m → g (j+1) ≤ g j)
    (hprefix : ∀ k ≤ m, ∑ j ∈ range k, h j ≤ ∑ j ∈ range k, g j)
    {l : ℕ → ℝ} (hl : Monotone l) (ha : Antitone (increment l)) :
    (1-p)^(m-1) * increment l 0 * ((∑ j ∈ range m, g j) - ∑ j ∈ range m, h j) ≤
      voterMean (range m) g l 0 - voterMean (range m) h l 0 := by
  let d j := g j - h j
  let z (t : ℝ) (j : ℕ) := h j + t*d j
  let a t j := voterMean ((range m).erase j) (z t) (increment l) 0
  let D t := ∑ j ∈ range m, a t j * d j
  have hd (t) : HasDerivAt (fun s ↦ voterMean (range m) (z s) l 0) (D t) t :=
    voterMean_hasDerivAt _ _ _ _ (fun j ↦ by
      simpa [z] using ((hasDerivAt_id t).mul_const (d j)).const_add (h j)) _ _
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s ↦ voterMean (range m) (z s) l 0) D
    zero_lt_one (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
  have hz (j) (hj : j < m) : z t j ∈ Set.Icc 0 p := by
    have e : z t j = (1-t)*h j+t*g j := by dsimp [z,d]; ring
    rw [e]
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (hh j hj).1)
      (mul_nonneg ht.1.le (hg j hj).1), by
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr (hh j hj).2),
          mul_nonneg ht.1.le (sub_nonneg.mpr (hg j hj).2)]⟩
  have hanti (j) (hj : j+1 < m) : a t (j+1) ≤ a t j := by
    apply ordered_marginals (mem_range.mpr (by omega)) (mem_range.mpr hj)
      (fun k hk ↦ ⟨(hz k (mem_range.mp hk)).1, (hz k (mem_range.mp hk)).2.trans hp⟩) _ ha
    dsimp [z,d]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr (hhs j hj)),
      mul_nonneg ht.1.le (sub_nonneg.mpr (hgs j hj))]
  have hdpos (k) (hk : k ≤ m) : 0 ≤ ∑ j ∈ range k, d j := by
    simpa [d, sum_sub_distrib] using sub_nonneg.mpr (hprefix k hk)
  have hη := voterMean_ge_no_failure (S := (range m).erase (m-1)) hp
    (fun j hj ↦ hz j (mem_range.mp (mem_of_mem_erase hj)))
    (fun j ↦ sub_nonneg.mpr (hl (Nat.le_succ j)) : ∀ j, 0 ≤ increment l j)
  rw [card_erase_of_mem (mem_range.mpr (by omega)), card_range] at hη
  have hsum := sum_nonpos (s := range (m-1)) (fun j hj ↦
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti j (by have := mem_range.mp hj; omega)))
      (hdpos (j+1) (by have := mem_range.mp hj; omega)))
  have hab := sum_range_by_parts (a t) d m
  simp only [smul_eq_mul] at hab
  have he₀ : z 0 = h := funext fun j ↦ by simp [z]
  have he₁ : z 1 = g := funext fun j ↦ by simp [z,d]
  rw [he₀, he₁, sub_zero, div_one] at he
  rw [← he]
  change _ ≤ ∑ j ∈ range m, a t j * d j
  rw [hab, ← sum_sub_distrib]
  change (1-p)^(m-1) * increment l 0 ≤ a t (m-1) at hη
  exact (mul_le_mul_of_nonneg_right hη (hdpos m le_rfl)).trans (by linarith only [hsum])

end ProgramEquilibrium
