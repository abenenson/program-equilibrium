module

public import ProgramEquilibrium.Threshold

public import ProgramEquilibrium.FirstHit
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Fintype.Lattice

/-!
# Bounds for first hits of sets of targets

A root in the target set contributes one hit immediately. A root outside it must spend
another call to see even the first target. The strict loss in the latter case determines
the equality condition.
-/

@[expose] public section
namespace ProgramEquilibrium.Routing

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ} (Q : Routing V p)

/-- The expected number of distinct members of a finite target set that the walk hits. -/
noncomputable def coverage (s : Finset V) (x : V) := ∑ i ∈ s, Q.firstHit x i

/-- Geometric bound including the vertex observed at time zero. -/
noncomputable def geom (p : ℝ) (m : ℕ) := ∑ k ∈ range m, p ^ k

theorem geom_nonneg (hp : 0 ≤ p) (m : ℕ) : 0 ≤ geom p m :=
  sum_nonneg fun k _ ↦ pow_nonneg hp k

theorem geom_succ (p : ℝ) (m : ℕ) : geom p (m + 1) = p * geom p m + 1 :=
  geom_sum_succ

theorem geom_pos (hp : 0 ≤ p) {m : ℕ} (hm : 0 < m) : 0 < geom p m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [geom_succ]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hp (geom_nonneg hp k)) zero_lt_one

omit [DecidableEq V] in
theorem weighted_le (x : V) {f : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ y, f y ≤ c) :
    ∑ y, Q.weight x y * f y ≤ p * c := calc
  _ ≤ ∑ y, Q.weight x y * c :=
    sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (h y) (Q.nonneg x y)
  _ ≤ p * c := by simpa only [← sum_mul] using
                    mul_le_mul_of_nonneg_right (Q.row_le x) hc

theorem coverage_of_not_mem {s : Finset V} {x : V} (hx : x ∉ s) :
    Q.coverage s x = ∑ y, Q.weight x y * Q.coverage s y := by
  unfold coverage
  calc
    _ = ∑ i ∈ s, ∑ y, Q.weight x y * Q.firstHit y i :=
      sum_congr rfl fun i hi ↦ Q.first_hit_of_ne fun e ↦ hx (e ▸ hi)
    _ = _ := by simp only [mul_sum]; rw [sum_comm]

theorem coverage_of_mem {s : Finset V} {x : V} (hx : x ∈ s) :
    Q.coverage s x = (∑ y, Q.weight x y * Q.coverage (s.erase x) y) + 1 := by
  have h := sum_erase_add s (Q.firstHit x) hx
  rw [Q.first_hit_self] at h
  change Q.coverage (s.erase x) x + 1 = Q.coverage s x at h
  rw [← h, Q.coverage_of_not_mem (notMem_erase x s)]

/-- Sharp range bound on any finite set of targets, including the starting vertex if present. -/
theorem coverage_le (s : Finset V) (x : V) : Q.coverage s x ≤ geom p s.card := by
  have : Nonempty V := ⟨x⟩
  induction s using Finset.strongInduction generalizing x with | H s ih =>
  obtain ⟨z, hz⟩ := Finite.exists_max (Q.coverage s)
  apply (hz x).trans
  by_cases hzs : z ∈ s
  · rw [Q.coverage_of_mem hzs, ← card_erase_add_one hzs, geom_succ]
    exact add_le_add_left (Q.weighted_le z (geom_nonneg Q.positive.le _)
      (ih _ (erase_ssubset hzs))) _
  · by_contra! h
    have hm := lt_of_le_of_lt (geom_nonneg Q.positive.le s.card) h
    have hbound := Q.weighted_le z hm.le hz
    rw [← Q.coverage_of_not_mem hzs] at hbound
    exact (not_lt_of_ge hbound) (mul_lt_of_lt_one_left hm Q.lt_one)

/-- Starting outside a nonempty target set precludes equality. -/
theorem coverage_lt_of_not_mem {s : Finset V} (hs : s.Nonempty) {x : V} (hx : x ∉ s) :
    Q.coverage s x < geom p s.card := by
  rw [Q.coverage_of_not_mem hx]
  have hg := geom_pos Q.positive.le (card_pos.mpr hs)
  exact (Q.weighted_le x hg.le (Q.coverage_le s)).trans_lt (mul_lt_of_lt_one_left hg Q.lt_one)

/-- Expected number of other roots whose walk hits the target. -/
noncomputable def exposure (target : V) := ∑ x ∈ univ.erase target, Q.firstHit x target

theorem geom_eq_threshold_add_one {n : ℕ} (hn : 0 < n) :
    geom p n = threshold n p + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [geom, threshold, sum_range_succ']

theorem sum_exposure :
    ∑ i, Q.exposure i = (∑ x, Q.coverage univ x) - Fintype.card V := by
  simp only [exposure, sum_erase_eq_sub (mem_univ _), first_hit_self, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul, mul_one, coverage]
  rw [sum_comm]

/-- Sum the columns jointly. An individual column can exceed the per-player average. -/
theorem sum_exposure_le (hn : 0 < Fintype.card V) :
    ∑ i, Q.exposure i ≤ Fintype.card V * threshold (Fintype.card V) p := by
  have h := sum_le_sum fun x (_ : x ∈ @univ V _) ↦ Q.coverage_le univ x
  rw [sum_const, nsmul_eq_mul, card_univ, geom_eq_threshold_add_one hn, mul_add,
    mul_one] at h
  rw [Q.sum_exposure]
  linarith

/-- Saturation in aggregate forces saturation separately at each root. -/
theorem sum_exposure_eq_iff (hn : 0 < Fintype.card V) :
    ∑ i, Q.exposure i = Fintype.card V * threshold (Fintype.card V) p ↔
      ∀ x, Q.coverage univ x = geom p (Fintype.card V) := by
  have h := sum_eq_sum_iff_of_le (fun x (_ : x ∈ @univ V _) ↦ Q.coverage_le univ x)
  simp only [sum_const, nsmul_eq_mul, card_univ, mem_univ, forall_true_left] at h
  rw [Q.sum_exposure, ← h, geom_eq_threshold_add_one hn, mul_add, mul_one]
  exact sub_eq_iff_eq_add

/-- Equality at a root propagates to every positive successor on the remaining targets. -/
theorem coverage_erase_eq {s : Finset V} {x : V} (hx : x ∈ s)
    (he : Q.coverage s x = geom p s.card) :
    (∀ y, 0 < Q.weight x y → Q.coverage (s.erase x) y = geom p (s.erase x).card) ∧
      ((s.erase x).Nonempty → ∑ y, Q.weight x y = p) := by
  let c := geom p (s.erase x).card
  have hc : 0 ≤ c := geom_nonneg Q.positive.le _
  have hterm (y : V) : Q.weight x y * Q.coverage (s.erase x) y ≤ Q.weight x y * c :=
    mul_le_mul_of_nonneg_left (Q.coverage_le _ _) (Q.nonneg _ _)
  rw [Q.coverage_of_mem hx, ← card_erase_add_one hx, geom_succ, add_left_inj] at he
  have hub : ∑ y, Q.weight x y * c ≤ p * c := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (Q.row_le x) hc
  have hsum := (sum_le_sum fun y _ ↦ hterm y).antisymm (hub.trans he.ge)
  constructor
  · intro y hy
    exact mul_left_cancel₀ hy.ne' ((sum_eq_sum_iff_of_le (fun z _ ↦ hterm z)).mp hsum y
      (mem_univ y))
  · intro hs
    have hmass := hsum.symm.trans he
    rw [← sum_mul] at hmass
    exact mul_right_cancel₀ (geom_pos Q.positive.le (card_pos.mpr hs)).ne' hmass

end ProgramEquilibrium.Routing
