module

public import ProgramEquilibrium.CycleRouting
public import Mathlib.Analysis.Convex.Jensen

/-! # Convex transformations of first-hit probabilities

Off-diagonal row sums over arbitrary target sets give weak submajorization by the
geometric sequence. Nondecreasing convex functions preserve the aggregate bound.
Positivity at the smallest geometric comparison point suffices for rigidity. Two disjoint
full-budget 2-cycles attain equality for the nondecreasing hinge `max 0 (t - p²)`.
-/

@[expose] public section
namespace ProgramEquilibrium.Routing

open Finset Set
variable {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ} (Q : Routing V p)

/-- The subset formulation of weak submajorization of an off-diagonal first-hit row. -/
theorem coverage_le_off_diagonal {s : Finset V} {x : V} (hx : x ∉ s) :
    Q.coverage s x ≤ ∑ k ∈ range s.card, p ^ (k + 1) := by
  rw [Q.coverage_of_not_mem hx]
  simpa only [geom, mul_sum, ← pow_succ'] using
    Q.weighted_le x (geom_nonneg Q.positive.le _) (Q.coverage_le s)

variable {g : ℝ → ℝ}

/-- Apply Jensen to the conditional successor distribution, assigning its residual mass to zero. -/
private theorem transform_step {s : Finset V} {x : V} (hx : x ∉ s)
    (hg : ConvexOn ℝ (Icc 0 p) g) (h0 : g 0 = 0) {a b : ℝ}
    (hab : a * b ∈ Icc 0 p) (hb : 0 < b) (hrow : ∑ y, Q.weight x y ≤ b) :
    ∑ i ∈ s, g (a * Q.firstHit x i) ≤
      ∑ y, (Q.weight x y / b) * ∑ i ∈ s, g (a * b * Q.firstHit y i) := by
  let w := fun y ↦ Q.weight x y / b
  have hw : ∑ y, w y ≤ 1 := by
    simpa only [w, div_eq_mul_inv, ← sum_mul] using (div_le_one hb).mpr hrow
  have hj (i : V) (hi : i ∈ s) :
      g (a * Q.firstHit x i) ≤ ∑ y, w y * g (a * b * Q.firstHit y i) := by
    have h := hg.map_add_sum_le (t := univ) (w := w)
      (p := fun y ↦ a * b * Q.firstHit y i) (v := 1 - ∑ y, w y) (q := 0)
      (fun y _ ↦ div_nonneg (Q.nonneg x y) hb.le) (sub_add_cancel _ _)
      (fun y _ ↦ ⟨mul_nonneg hab.1 (Q.first_hit_mem y i).1,
        (mul_le_of_le_one_right hab.1 (Q.first_hit_mem y i).2).trans hab.2⟩)
      (sub_nonneg.mpr hw) ⟨le_rfl, Q.positive.le⟩
    simp only [smul_eq_mul, mul_zero, zero_add, h0] at h
    convert h using 2
    rw [Q.first_hit_of_ne (i := x) (target := i) (fun e ↦ hx (e ▸ hi)), mul_sum]
    apply sum_congr rfl
    intro y _
    dsimp [w]
    field_simp
  calc
    _ ≤ ∑ i ∈ s, ∑ y, w y * g (a * b * Q.firstHit y i) := sum_le_sum hj
    _ = _ := by simp only [mul_sum, w]; rw [sum_comm]

private theorem transformed_coverage (s : Finset V) (x : V)
    (hg : ConvexOn ℝ (Icc 0 p) g) (h0 : g 0 = 0) (hg0 : ∀ z ∈ Icc 0 p, 0 ≤ g z)
    {a : ℝ} (ha : a ∈ Icc 0 p) :
    ∑ i ∈ s, g (a * Q.firstHit x i) ≤ ∑ k ∈ range s.card, g (a * p ^ k) := by
  have : Nonempty V := ⟨x⟩
  induction s using Finset.strongInduction generalizing x a with | H s ih =>
  obtain ⟨z, hz⟩ := Finite.exists_max (fun y ↦ ∑ i ∈ s, g (a * Q.firstHit y i))
  apply (hz x).trans
  have ha' : a * p ∈ Icc 0 p :=
    ⟨mul_nonneg ha.1 Q.positive.le, (mul_le_of_le_one_right ha.1 Q.lt_one.le).trans ha.2⟩
  by_cases hzs : z ∈ s
  · let t := s.erase z
    have hstep := Q.transform_step (notMem_erase z s) hg h0 ha' Q.positive (Q.row_le z)
    let C := ∑ k ∈ range t.card, g (a * p * p ^ k)
    have hC : 0 ≤ C := sum_nonneg fun k _ ↦ hg0 _
      ⟨mul_nonneg ha'.1 (pow_nonneg Q.positive.le _),
       (mul_le_of_le_one_right ha'.1 (pow_le_one₀ Q.positive.le Q.lt_one.le)).trans ha'.2⟩
    have hrest : ∑ i ∈ t, g (a * Q.firstHit z i) ≤ C := calc
      _ ≤ _ := hstep
      _ ≤ ∑ y, Q.weight z y / p * C := sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (ih t (erase_ssubset hzs) y ha')
          (div_nonneg (Q.nonneg _ _) Q.positive.le)
      _ ≤ C := by
        rw [← sum_mul]
        simp only [div_eq_mul_inv, ← sum_mul]
        rw [← div_eq_mul_inv]
        exact mul_le_of_le_one_left hC ((div_le_one Q.positive).mpr (Q.row_le z))
    rw [← sum_erase_add s _ hzs, Q.first_hit_self, mul_one,
      ← card_erase_add_one hzs, sum_range_succ']
    simpa [C, t, pow_succ', mul_assoc, add_comm] using add_le_add_right hrest (g a)
  · have hstep := Q.transform_step hzs hg h0 (b := 1) (by simpa using ha) one_pos
        ((Q.row_le z).trans Q.lt_one.le)
    simp only [div_one, mul_one] at hstep
    have hnon : 0 ≤ ∑ i ∈ s, g (a * Q.firstHit z i) := sum_nonneg fun i _ ↦
      hg0 _ ⟨mul_nonneg ha.1 (Q.first_hit_mem _ _).1,
        (mul_le_of_le_one_right ha.1 (Q.first_hit_mem _ _).2).trans ha.2⟩
    have hle := hstep.trans (Q.weighted_le z hnon hz)
    have hz0 : (∑ i ∈ s, g (a * Q.firstHit z i)) = 0 := by
      exact le_antisymm (le_of_not_gt fun h ↦ (not_lt_of_ge hle) (mul_lt_of_lt_one_left h Q.lt_one)) hnon
    rw [hz0]
    exact sum_nonneg fun k _ ↦ hg0 _ ⟨mul_nonneg ha.1 (pow_nonneg Q.positive.le k),
      (mul_le_of_le_one_right ha.1 (pow_le_one₀ Q.positive.le Q.lt_one.le)).trans ha.2⟩

/-- Transformed off-diagonal column exposure of a potential deviator. -/
noncomputable def aggregate (g : ℝ → ℝ) (i : V) :=
  ∑ x ∈ univ.erase i, g (Q.firstHit x i)

/-- Common column exposure on a full-budget cycle. -/
noncomputable def cycleAggregate (g : ℝ → ℝ) (p : ℝ) (n : ℕ) :=
  ∑ k ∈ range (n - 1), g (p ^ (k + 1))

theorem row_aggregate_le (hg : ConvexOn ℝ (Icc 0 p) g) (h0 : g 0 = 0)
    (hg0 : ∀ z ∈ Icc 0 p, 0 ≤ g z) (x : V) :
    ∑ i ∈ univ.erase x, g (Q.firstHit x i) ≤ cycleAggregate g p (Fintype.card V) := by
  let s := univ.erase x
  have h := Q.transform_step (s := s) (notMem_erase x univ) hg h0
    (a := 1) (b := p) (by simpa using Q.positive.le) Q.positive (Q.row_le x)
  simp only [one_mul] at h
  let C := ∑ k ∈ range s.card, g (p * p ^ k)
  have hC : 0 ≤ C := sum_nonneg fun k _ ↦ hg0 _
    ⟨mul_nonneg Q.positive.le (pow_nonneg Q.positive.le _),
     mul_le_of_le_one_right Q.positive.le (pow_le_one₀ Q.positive.le Q.lt_one.le)⟩
  have hle : ∑ i ∈ s, g (Q.firstHit x i) ≤ C := calc
    _ ≤ _ := h
    _ ≤ ∑ y, Q.weight x y / p * C := sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (Q.transformed_coverage s y hg h0 hg0 ⟨Q.positive.le, le_rfl⟩)
        (div_nonneg (Q.nonneg _ _) Q.positive.le)
    _ ≤ C := by
      simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_le_of_le_one_left hC (by
        rw [← div_eq_mul_inv, div_le_one Q.positive]; exact Q.row_le x)
  simpa [s, C, cycleAggregate, pow_succ'] using hle

/-- Convex aggregate bound, with nonnegativity on the interval sufficient by convexity at zero. -/
theorem sum_aggregate_le (hg : ConvexOn ℝ (Icc 0 p) g) (h0 : g 0 = 0)
    (hg0 : ∀ z ∈ Icc 0 p, 0 ≤ g z) :
    ∑ i, Q.aggregate g i ≤ Fintype.card V * cycleAggregate g p (Fintype.card V) := by
  have h := sum_le_sum (s := univ) fun x _ ↦ Q.row_aggregate_le hg h0 hg0 x
  simp only [aggregate, sum_erase_eq_sub (mem_univ _), first_hit_self, sum_sub_distrib,
    sum_const, card_univ, nsmul_eq_mul] at h ⊢
  rwa [sum_comm] at h

/-- Some column satisfies the geometric bound for every nondecreasing convex transform.
The bound includes transforms that vanish at the smallest geometric comparison point. -/
theorem exists_aggregate_le [Nonempty V] (hg : ConvexOn ℝ (Icc 0 p) g)
    (hm : MonotoneOn g (Icc 0 p)) (h0 : g 0 = 0) :
    ∃ i, Q.aggregate g i ≤ cycleAggregate g p (Fintype.card V) := by
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun i _ ↦ h i
  simp only [sum_const, card_univ, nsmul_eq_mul] at hlt
  exact hlt.not_ge (Q.sum_aggregate_le hg h0 fun z hz ↦
    h0 ▸ hm ⟨le_rfl, Q.positive.le⟩ hz hz.1)

/-- The transformed deficit controls the ordinary exposure deficit whenever the geometric
comparison values dominate the given linear function. -/
theorem aggregate_deficit (hg : ConvexOn ℝ (Icc 0 p) g) (h0 : g 0 = 0)
    {a : ℝ} (ha : 0 ≤ a) (hline : ∀ k < Fintype.card V - 1, a * p ^ (k+1) ≤ g (p ^ (k+1))) :
    (∑ i, Q.aggregate g i) - a * ∑ i, Q.exposure i ≤
      Fintype.card V * (cycleAggregate g p (Fintype.card V) -
        a * threshold (Fintype.card V) p) := by
  let f := fun z ↦ max (g z - a * z) 0
  have hconv : ConvexOn ℝ (Icc 0 p) f :=
    (hg.sub ((concaveOn_id hg.1).smul ha)).sup (convexOn_const _ hg.1)
  have h := Q.sum_aggregate_le hconv (by simp [f, h0]) (fun z _ ↦ le_max_right _ _)
  have hcycle : cycleAggregate f p (Fintype.card V) =
      cycleAggregate g p (Fintype.card V) - a * threshold (Fintype.card V) p := by
    simp only [cycleAggregate, threshold, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k hk ↦ max_eq_left (sub_nonneg.mpr (hline k (mem_range.mp hk)))
  rw [← hcycle]
  apply le_trans _ h
  simp only [aggregate, exposure, mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun i _ ↦ sum_le_sum fun x _ ↦ le_max_left _ _

/-- Every transformed column on a single spanning cycle has the geometric value. -/
theorem aggregate_on_cycle {σ : Equiv.Perm V} (hσ : Q.OnCycle σ) (i : V) (g : ℝ → ℝ) :
    Q.aggregate g i = cycleAggregate g p (Fintype.card V) := by
  have hcy : (σ⁻¹).IsCycleOn (↑(univ : Finset V) : Set V) := by simpa using hσ.1.inv
  let predAt (k : Fin (Fintype.card V)) := (σ⁻¹ ^ (k : ℕ)) i
  have hb : Function.Bijective predAt := by
    constructor
    · intro a b hab
      exact Fin.ext (hcy.injOn_pow_apply (mem_univ i) a.isLt b.isLt hab)
    · intro j
      obtain ⟨k, hk, h⟩ := hcy.exists_pow_eq (mem_univ i) (mem_univ j)
      exact ⟨⟨k, hk⟩, h⟩
  have hcol : ∑ x, g (Q.firstHit x i) = ∑ k ∈ range (Fintype.card V), g (p ^ k) := calc
    _ = ∑ k, g (Q.firstHit (predAt k) i) := (hb.sum_comp _).symm
    _ = ∑ k : Fin (Fintype.card V), g (p ^ (k : ℕ)) :=
      sum_congr rfl fun k _ ↦ congrArg g (Q.first_hit_cycle_predecessor hσ i k.isLt)
    _ = _ := Fin.sum_univ_eq_sum_range (fun k ↦ g (p ^ k)) _
  have : Nonempty V := ⟨i⟩
  rw [aggregate, sum_erase_eq_sub (mem_univ i), Q.first_hit_self, hcol, cycleAggregate]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := V)).ne'
  simp [hk, sum_range_succ']

/-- Equality of the least column with the universal bound forces a spanning cycle when
the nondecreasing convex transform is positive at the smallest geometric comparison point. -/
theorem critical_aggregate_iff (hn : 2 ≤ Fintype.card V)
    (hg : ConvexOn ℝ (Icc 0 p) g) (hm : MonotoneOn g (Icc 0 p)) (h0 : g 0 = 0)
    (ha : 0 < g (p ^ (Fintype.card V - 1))) :
    (∀ i, cycleAggregate g p (Fintype.card V) ≤ Q.aggregate g i) ↔ ∃ σ, Q.OnCycle σ := by
  constructor
  · intro h
    have hmem (k : ℕ) (hk : 0 < k) : p ^ k ∈ Icc 0 p :=
      ⟨pow_nonneg Q.positive.le _, by simpa using (pow_le_pow_of_le_one Q.positive.le Q.lt_one.le hk)⟩
    have hd := Q.aggregate_deficit hg h0 ha.le (fun k hk ↦
      (mul_le_of_le_one_right ha.le (pow_le_one₀ Q.positive.le Q.lt_one.le)).trans
        (hm (hmem _ (by omega)) (hmem _ (by omega)) (pow_le_pow_of_le_one Q.positive.le Q.lt_one.le
          (show k + 1 ≤ Fintype.card V - 1 by omega))))
    have ht := sum_le_sum (s := univ) (fun i _ ↦ h i)
    simp only [sum_const, card_univ, nsmul_eq_mul] at ht
    apply Q.exists_on_cycle_of_sum_eq hn
    apply (Q.sum_exposure_le (by omega)).antisymm
    apply le_of_not_gt
    intro hlt
    have := mul_lt_mul_of_pos_left hlt ha
    nlinarith only [hd, ht, this]
  · rintro ⟨σ, hσ⟩ i
    exact (Q.aggregate_on_cycle hσ i g).ge

/-- The identity transform recovers the additive exposure bound and its equality criterion. -/
theorem additive_critical_iff (hn : 2 ≤ Fintype.card V) :
    (∀ i, threshold (Fintype.card V) p ≤ Q.exposure i) ↔ ∃ σ, Q.OnCycle σ :=
  Q.critical_aggregate_iff (g := id) hn (convexOn_id (convex_Icc ..))
    (monotone_id.monotoneOn _) rfl (pow_pos Q.positive _)

end ProgramEquilibrium.Routing
