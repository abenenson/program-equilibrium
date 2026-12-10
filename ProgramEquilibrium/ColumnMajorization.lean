module

public import ProgramEquilibrium.ConvexExposure
public import ProgramEquilibrium.CutBound
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Algebra.BigOperators.Field

/-! # Simultaneous geometric bounds on a target's first-hit column

Normalize the Green matrix by its diagonal and reverse the routing. A minimum
of the reversing weights divided by the Green diagonal selects a single column
dominated by its reversed row, at every subset simultaneously.
-/

@[expose] public section
namespace ProgramEquilibrium.Routing
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ} (Q : Routing V p)

/-- Probability of avoiding a return after the initial visit to i. -/
noncomputable def escape (i : V) := 1 - ∑ y, Q.weight i y * Q.firstHit y i

private theorem escape_pos (i : V) : 0 < Q.escape i := by
  apply sub_pos.mpr
  exact (by simpa using Q.weighted_le i zero_le_one (fun y ↦ (Q.first_hit_mem y i).2) :
    ∑ y, Q.weight i y * Q.firstHit y i ≤ p).trans_lt Q.lt_one

/-- Green matrix, computed from first hits and the escape probability following a visit. -/
noncomputable def green : Matrix V V ℝ := fun x i ↦ Q.firstHit x i / Q.escape i

theorem green_nonneg (x i : V) : 0 ≤ Q.green x i :=
  div_nonneg (Q.first_hit_mem x i).1 (Q.escape_pos i).le

theorem green_diag_pos (i : V) : 0 < Q.green i i := by
  simp [green, Q.escape_pos]

private theorem green_left :
    (1 - Matrix.of Q.weight) * Q.green = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  ext x i
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, green, ← mul_div_assoc, ← sum_div]
  by_cases he : x = i
  · subst x
    rw [Q.first_hit_self, ← sub_div, Matrix.one_apply_eq, div_eq_one_iff_eq (Q.escape_pos i).ne']
    rfl
  · rw [← Q.first_hit_of_ne he, sub_self, Matrix.one_apply_ne he]

private theorem green_right (x i : V) :
    ∑ y, Q.green x y * Q.weight y i = Q.green x i - (1 : Matrix V V ℝ) x i := by
  have he := mul_eq_one_comm.mp Q.green_left
  rw [Matrix.mul_sub, Matrix.mul_one] at he
  have h := congrFun (congrFun he x) i
  change Q.green x i - ∑ y, Q.green x y * Q.weight y i = _ at h
  linarith

private noncomputable def reverse {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (π : V → ℝ) (hπ : ∀ x, 0 < π x) (hrow : ∀ i, ∑ x, π x * Q.weight x i ≤ r * π i) :
    Routing V r where
  weight i x := π x * Q.weight x i / π i
  nonneg i x := div_nonneg (mul_nonneg (hπ x).le (Q.nonneg ..)) (hπ i).le
  row_le i := by rw [← sum_div]; exact (div_le_iff₀ (hπ i)).mpr (hrow i)
  positive := hr
  lt_one := hr'

private theorem reversed_hit {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (π : V → ℝ) (hπ : ∀ x, 0 < π x) (hrow : ∀ i, ∑ x, π x * Q.weight x i ≤ r * π i)
    (i x : V) :
    (Q.reverse hr hr' π hπ hrow).firstHit i x = π x / π i * Q.green x i / Q.green x x := by
  let B := Q.reverse hr hr' π hπ hrow
  symm
  apply congrFun (B.first_hit_unique x _ ?_) i
  funext z
  rw [hitStep]
  split_ifs with hz
  · subst z
    field_simp [(hπ x).ne', (Q.green_diag_pos x).ne']
  · change (∑ y, (π y * Q.weight y z / π z) * (π x / π y * Q.green x y / Q.green x x)) = _
    calc
      _ = ∑ y, π x / π z / Q.green x x * (Q.green x y * Q.weight y z) := by
        apply sum_congr rfl
        intro y _
        field_simp [(hπ y).ne']
      _ = _ := by
        rw [← mul_sum, Q.green_right, Matrix.one_apply_ne (Ne.symm hz), sub_zero]
        ring

private theorem forward_hit (i x : V) : Q.firstHit x i = Q.green x i / Q.green i i := by
  simp [green, (Q.escape_pos i).ne']

/-- A positive subinvariant measure gives a reversed row majorant at the vertex
minimizing its mass relative to the diagonal Green function. -/
private theorem dominates_column {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (π : V → ℝ) (hπ : ∀ x, 0 < π x) (hrow : ∀ i, ∑ x, π x * Q.weight x i ≤ r * π i)
    {i : V} (hi : ∀ x, π i / Q.green i i ≤ π x / Q.green x x) (x : V) :
    Q.firstHit x i ≤ (Q.reverse hr hr' π hπ hrow).firstHit i x := by
  rw [Q.reversed_hit, Q.forward_hit]
  have hx := (div_le_div_iff₀ (Q.green_diag_pos i) (Q.green_diag_pos x)).mp (hi x)
  field_simp [(hπ i), Q.green_diag_pos i, Q.green_diag_pos x]
  nlinarith only [mul_le_mul_of_nonneg_left hx (Q.green_nonneg x i)]

private theorem discounted_weights {r : ℝ} (hpr : p < r) :
    ∃ π : V → ℝ, (∀ x, 0 < π x) ∧ ∀ i, ∑ x, π x * Q.weight x i ≤ r * π i := by
  have hr := Q.positive.trans hpr
  let A : Routing V (p/r) := {
    weight := fun x y ↦ Q.weight x y / r
    nonneg := fun x y ↦ div_nonneg (Q.nonneg ..) hr.le
    row_le := fun x ↦ by rw [← sum_div]; exact div_le_div_of_nonneg_right (Q.row_le x) hr.le
    positive := div_pos Q.positive hr
    lt_one := (div_lt_one hr).mpr hpr }
  let π := fun x ↦ ∑ z, A.green z x
  refine ⟨π, fun x ↦ (A.green_diag_pos x).trans_le (single_le_sum
    (fun z _ ↦ A.green_nonneg z x) (mem_univ x)), fun i ↦ ?_⟩
  have he (z : V) : ∑ x, A.green z x * Q.weight x i =
      (A.green z i - (1 : Matrix V V ℝ) z i)*r := by
    rw [← A.green_right, sum_mul]
    apply sum_congr rfl
    intro x _
    dsimp only [A]
    field_simp
  dsimp only [π]
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [he]
  rw [mul_comm, sum_mul]
  apply sum_le_sum
  intro z _
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (by
    by_cases h : z = i <;> simp [Matrix.one_apply, h])) hr.le

/-- One and the same column satisfies the geometric bound on every off-diagonal subset. -/
theorem exists_column_prefix_le [Nonempty V] :
    ∃ i, ∀ s : Finset V, i ∉ s → ∑ x ∈ s, Q.firstHit x i ≤ ∑ k ∈ range s.card, p^(k+1) := by
  classical
  have hnear {r : ℝ} (hr : p < r) (hr' : r < 1) : ∃ i, ∀ s : Finset V, i ∉ s →
      ∑ x ∈ s, Q.firstHit x i ≤ ∑ k ∈ range s.card, r^(k+1) := by
    obtain ⟨π, hπ, hrow⟩ := Q.discounted_weights hr
    obtain ⟨i, _, hi⟩ := exists_min_image univ (fun x ↦ π x / Q.green x x) univ_nonempty
    refine ⟨i, fun s hs ↦ (sum_le_sum fun x _ ↦ Q.dominates_column (Q.positive.trans hr)
      hr' π hπ hrow (fun z ↦ hi z (mem_univ z)) x).trans ?_⟩
    exact (Q.reverse (Q.positive.trans hr) hr' π hπ hrow).coverage_le_off_diagonal hs
  let good (i : V) := {r : ℝ | ∀ s : Finset V, i ∉ s →
    ∑ x ∈ s, Q.firstHit x i ≤ ∑ k ∈ range s.card, r^(k+1)}
  have hclosed (i : V) : IsClosed (good i) := by
    simp only [good, Set.ofPred_forall]
    exact isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const
      (by fun_prop)
  have hc := isClosed_iUnion_of_finite hclosed
  have hsub : Set.Ioo p 1 ⊆ ⋃ i, good i := fun r hr ↦ Set.mem_iUnion.mpr (hnear hr.1 hr.2)
  exact Set.mem_iUnion.mp (hc.closure_subset_iff.mpr hsub
    (by rw [closure_Ioo Q.lt_one.ne]; exact Set.left_mem_Icc.mpr Q.lt_one.le))

private abbrev ReversePair (V : Type*) := (V → V → Set.Icc (0:ℝ) 1) × (V → V → Set.Icc (0:ℝ) 1)

/-- A single target is dominated entrywise by one row of a reversed routing at
the original budget. Compactness retains the row even for reducible routings. -/
theorem exists_reverse_majorant [Nonempty V] :
    ∃ i, ∃ B : Routing V p, ∀ x, Q.firstHit x i ≤ B.firstHit i x := by
  classical
  let feasible (i : V) : Set (ℝ × ReversePair V) := {z |
    (∀ x, ∑ j, (z.2.1 x j : ℝ) ≤ z.1) ∧
    (∀ x j, (z.2.2 x j : ℝ) = if x = j then 1 else ∑ y, (z.2.1 x y : ℝ)*(z.2.2 y j : ℝ)) ∧
    ∀ x, Q.firstHit x i ≤ (z.2.2 i x : ℝ)}
  have hc (i) : IsClosed (Prod.fst '' feasible i) := by
    apply isClosedMap_fst_of_compactSpace
    simp only [feasible,Set.ofPred_and,Set.ofPred_forall]
    refine (isClosed_iInter fun x ↦ isClosed_le (continuous_finsetSum _ fun _ _ ↦ by fun_prop)
      continuous_fst).inter ((isClosed_iInter fun x ↦ isClosed_iInter fun j ↦
      isClosed_eq (by fun_prop) ?_).inter (isClosed_iInter fun x ↦ isClosed_le continuous_const
        (by fun_prop)))
    by_cases he : x = j
    · simp [he,continuous_const]
    · simp only [he,↓reduceIte]
      exact continuous_finsetSum _ fun _ _ ↦ by fun_prop
  have hsub : Set.Ioo p 1 ⊆ ⋃ i, Prod.fst '' feasible i := by
    intro r hr
    obtain ⟨π,hπ,hw⟩ := Q.discounted_weights hr.1
    obtain ⟨i,_,hi⟩ := exists_min_image univ (fun x ↦ π x / Q.green x x) univ_nonempty
    let B := Q.reverse (Q.positive.trans hr.1) hr.2 π hπ hw
    let W x j : Set.Icc (0:ℝ) 1 := ⟨B.weight x j,B.nonneg ..,
      ((single_le_sum (fun y _ ↦ B.nonneg x y) (mem_univ j)).trans (B.row_le x)).trans hr.2.le⟩
    exact Set.mem_iUnion.mpr ⟨i,⟨r,W,fun x j ↦ ⟨B.firstHit x j,B.first_hit_mem ..⟩⟩,
      ⟨B.row_le,B.first_hit_eq,Q.dominates_column _ _ π hπ hw (fun x ↦ hi x (mem_univ _))⟩,rfl⟩
  have hlim := (isClosed_iUnion_of_finite hc).closure_subset_iff.mpr hsub
    (by rw [closure_Ioo Q.lt_one.ne]; exact Set.left_mem_Icc.mpr Q.lt_one.le)
  obtain ⟨i,⟨r,W,H⟩,h,hr⟩ := Set.mem_iUnion.mp hlim
  change r = p at hr
  subst r
  let B : Routing V p := ⟨fun x j ↦ W x j,fun x j ↦ (W x j).2.1,h.1,Q.positive,Q.lt_one⟩
  refine ⟨i,B,fun x ↦ (h.2.2 x).trans_eq ?_⟩
  exact congrFun (B.first_hit_unique x (fun y ↦ (H y x : ℝ))
    (funext fun y ↦ (h.2.1 y x).symm)) i

/-- One column satisfies the convex exposure bound for every nondecreasing
convex transform simultaneously, including transforms discontinuous at p. -/
theorem exists_common_aggregate_le [Nonempty V] :
    ∃ i, ∀ g : ℝ → ℝ, ConvexOn ℝ (Set.Icc 0 p) g → MonotoneOn g (Set.Icc 0 p) →
      g 0 = 0 → Q.aggregate g i ≤ cycleAggregate g p (Fintype.card V) := by
  obtain ⟨i,B,hdom⟩ := Q.exists_reverse_majorant
  refine ⟨i,fun g hg hm hz ↦ ?_⟩
  have off (R : Routing V p) {x j : V} (hne : x ≠ j) : R.firstHit x j ∈ Set.Icc 0 p := by
    refine ⟨(R.first_hit_mem ..).1,?_⟩
    rw [R.first_hit_of_ne hne]
    simpa using R.weighted_le x zero_le_one (fun y ↦ (R.first_hit_mem y j).2)
  apply le_trans _ (B.row_aggregate_le hg hz (fun z h ↦ hz ▸ hm ⟨le_rfl,Q.positive.le⟩ h h.1) i)
  exact sum_le_sum fun x hx ↦ hm (off Q (ne_of_mem_erase hx)) (off B (ne_of_mem_erase hx).symm) (hdom x)

open Filter Set
open scoped Topology

/-- Compactness of the normalized discounted occupation measures gives a nonzero
subinvariant weight at p. Strong connectivity propagates its positive support. -/
private theorem positive_weights [Nonempty V]
    (hconn : ∀ x y, Relation.ReflTransGen (fun x y ↦ 0 < Q.weight x y) x y) :
    ∃ π : V → ℝ, (∀ x, 0 < π x) ∧ ∀ i, ∑ x, π x * Q.weight x i ≤ p * π i := by
  classical
  let r (k : ℕ) := p + 1/((k : ℝ)+1)
  have hr (k : ℕ) : p < r k := lt_add_of_pos_right _ (by positivity)
  choose v hv hrow using fun k ↦ Q.discounted_weights (hr k)
  let total k := ∑ x, v k x
  have ht (k) : 0 < total k := sum_pos (fun x _ ↦ hv k x) univ_nonempty
  let u k x := v k x / total k
  have hcube (k) : u k ∈ Set.Icc (0 : V → ℝ) 1 := by
    refine ⟨fun x ↦ div_nonneg (hv k x).le (ht k).le, fun x ↦ (div_le_one (ht k)).mpr ?_⟩
    exact single_le_sum (fun z _ ↦ (hv k z).le) (mem_univ x)
  obtain ⟨π, hπ, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hcube
  have htotal (k) : ∑ x, u k x = 1 := by simp [u, ← sum_div, total, (ht k).ne']
  have hlimsum := tendsto_finsetSum univ fun x _ ↦ tendsto_pi_nhds.mp hlim x
  have hsum : ∑ x, π x = 1 := tendsto_nhds_unique hlimsum (by
    simpa only [Function.comp_apply, htotal] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1)))
  have hrp : Tendsto r atTop (𝓝 p) := by
    simpa [r] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hbound (i) : ∑ x, π x * Q.weight x i ≤ p * π i := by
    apply le_of_tendsto_of_tendsto' (tendsto_finsetSum univ (fun x _ ↦
      (tendsto_pi_nhds.mp hlim x).mul_const (Q.weight x i))) ((hrp.comp hφ.tendsto_atTop).mul
        (tendsto_pi_nhds.mp hlim i))
    intro k
    change ∑ x, v (φ k) x / total (φ k) * Q.weight x i ≤ r (φ k) * (v (φ k) i / total (φ k))
    simp_rw [div_mul_eq_mul_div, ← sum_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hrow _ _) (ht _).le
  obtain ⟨x, hx⟩ : ∃ x, 0 < π x := by
    by_contra! h
    linarith [sum_nonpos (s := univ) (fun x _ ↦ h x)]
  refine ⟨π, fun y ↦ ?_, hbound⟩
  induction hconn x y with
  | refl => exact hx
  | @tail a y _ h ih =>
    have hpos := (mul_pos ih h).trans_le ((single_le_sum (fun z _ ↦
      mul_nonneg (hπ.1 z) (Q.nonneg z y)) (mem_univ a)).trans (hbound y))
    exact pos_of_mul_pos_right hpos Q.positive.le

private theorem hit_pos_of_reaches {x y : V}
    (h : Relation.ReflTransGen (fun x y ↦ 0 < Q.weight x y) x y) : 0 < Q.firstHit x y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => simp
  | @head a z ha _ ih =>
    by_cases he : a = y
    · simp [he]
    · rw [Q.first_hit_of_ne he]
      exact (mul_pos ha ih).trans_le (single_le_sum
        (fun j _ ↦ mul_nonneg (Q.nonneg a j) (Q.first_hit_mem j y).1) (mem_univ z))

private theorem strict_column_connected [Nonempty V] (hn : 2 ≤ Fintype.card V)
    (hconn : ∀ x y, Relation.ReflTransGen (fun x y ↦ 0 < Q.weight x y) x y)
    (hcy : ¬ ∃ σ, Q.OnCycle σ) :
    ∃ i, (∀ s : Finset V, i ∉ s → ∑ x ∈ s, Q.firstHit x i ≤ ∑ k ∈ range s.card, p^(k+1)) ∧
      Q.exposure i < threshold (Fintype.card V) p := by
  classical
  obtain ⟨π, hπ, hrow⟩ := Q.positive_weights hconn
  let w x := π x / Q.green x x
  let B := Q.reverse Q.positive Q.lt_one π hπ hrow
  obtain ⟨i, _, hi⟩ := exists_min_image univ w univ_nonempty
  have hm (j) (h : ∀ x, w j ≤ w x) (s : Finset V) (hs : j ∉ s) :
      ∑ x ∈ s, Q.firstHit x j ≤ ∑ k ∈ range s.card, p^(k+1) :=
    (sum_le_sum fun x _ ↦ Q.dominates_column Q.positive Q.lt_one π hπ hrow h x).trans
      (B.coverage_le_off_diagonal hs)
  by_cases he : ∀ x, w x = w i
  · obtain ⟨j,hj⟩ : ∃ j, Q.exposure j < threshold (Fintype.card V) p := by
      by_contra! h
      apply hcy (Q.exists_on_cycle_of_sum_eq hn ((Q.sum_exposure_le (by omega)).antisymm ?_))
      simpa using sum_le_sum (s := univ) (fun j _ ↦ h j)
    exact ⟨j, hm j (fun x ↦ le_of_eq ((he j).trans (he x).symm)), hj⟩
  · obtain ⟨x, hx⟩ := not_forall.mp he
    have hlt := lt_of_le_of_ne (hi x (mem_univ _)) (Ne.symm hx)
    have hentry : Q.firstHit x i < B.firstHit i x := by
      rw [Q.reversed_hit, Q.forward_hit]
      have hpos : 0 < Q.green x i := div_pos (Q.hit_pos_of_reaches (hconn x i)) (Q.escape_pos i)
      have hmul := (div_lt_div_iff₀ (Q.green_diag_pos i) (Q.green_diag_pos x)).mp hlt
      field_simp [hπ i, Q.green_diag_pos i, Q.green_diag_pos x]
      linarith only [hmul]
    have hsum := sum_lt_sum (s := univ.erase i)
      (fun z _ ↦ Q.dominates_column Q.positive Q.lt_one π hπ hrow (fun y ↦ hi y (mem_univ y)) z)
      ⟨x, mem_erase.mpr ⟨fun h ↦ hx (congrArg w h), mem_univ _⟩, hentry⟩
    have hb := B.coverage_le_off_diagonal (s := univ.erase i) (x := i) (by simp)
    simp only [card_erase_of_mem (mem_univ i), card_univ] at hb
    exact ⟨i, hm i (fun y ↦ hi y (mem_univ y)), hsum.trans_le hb⟩

private noncomputable def restrictTo (C : Finset V) : Routing C p where
  weight x y := Q.weight x y
  nonneg _ _ := Q.nonneg ..
  row_le x := by
    rw [univ_eq_attach, sum_attach C (Q.weight x)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ C) (fun y _ _ ↦ Q.nonneg x y)).trans
      (Q.row_le x)
  positive := Q.positive
  lt_one := Q.lt_one

/-- A noncycle has a single column with all prefix bounds and a strict total bound.
For a proper source cut it suffices to apply the weak theorem on the restricted
routing; the cut need not be minimal. -/
theorem exists_strict_column {n : ℕ} (A : Routing (Fin n) p) (hn : 2 ≤ n)
    (hcy : ¬ ∃ σ, A.OnCycle σ) :
    ∃ i, (∀ s : Finset (Fin n), i ∉ s →
      ∑ x ∈ s, A.firstHit x i ≤ ∑ k ∈ range s.card, p^(k+1)) ∧
      A.exposure i < threshold n p := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  by_cases hconn : ∀ x y, Relation.ReflTransGen (fun x y ↦ 0 < A.weight x y) x y
  · simpa using A.strict_column_connected (by simpa using hn) hconn hcy
  push Not at hconn
  obtain ⟨u,v,hu⟩ := hconn
  let C := univ.filter fun x ↦ Relation.ReflTransGen (fun x y ↦ 0 < A.weight x y) x v
  have hv : v ∈ C := mem_filter.mpr ⟨mem_univ _, .refl⟩
  have hout : u ∉ C := fun h ↦ hu (mem_filter.mp h).2
  have : Nonempty C := ⟨⟨v,hv⟩⟩
  have hcut (x) (hx : x ∉ C) (y) (hy : y ∈ C) : A.weight x y = 0 := by
    by_contra h
    exact hx (mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hy).2).head
      (lt_of_le_of_ne (A.nonneg ..) (Ne.symm h))⟩)
  let B := A.restrictTo C
  obtain ⟨i,hi⟩ := B.exists_column_prefix_le
  have heq (x : C) : A.firstHit x i = B.firstHit x i := by
    apply congrFun (B.first_hit_unique i (fun y ↦ A.firstHit y i) ?_) x
    funext z
    rw [hitStep]
    split_ifs with hz
    · simp [hz]
    · rw [A.first_hit_of_ne (show z.val ≠ i.val from fun e ↦ hz (Subtype.ext e))]
      change ∑ y : C, A.weight z y * A.firstHit y i = ∑ y, A.weight z y * A.firstHit y i
      rw [univ_eq_attach, sum_attach C (fun y ↦ A.weight z y * A.firstHit y i)]
      exact sum_subset (subset_univ C) fun y _ hy ↦ by rw [A.hit_zero_across_cut C hcut i.2 hy,
        mul_zero]
  have hsmall (s : Finset (Fin n)) (hs : i.val ∉ s) :
      ∑ x ∈ s, A.firstHit x i ≤ ∑ k ∈ range (s.filter (· ∈ C)).card, p^(k+1) := by
    have hb := hi (s.subtype (· ∈ C)) (by simpa using hs)
    simp only [← heq, sum_subtype_eq_sum_filter (f := fun x ↦ A.firstHit x i)] at hb
    rw [← sum_filter_of_ne (p := (· ∈ C)) (fun x _ h ↦ by
      by_contra hx
      exact h (A.hit_zero_across_cut C hcut i.2 hx))]
    simpa using hb
  refine ⟨i, fun s hs ↦ (hsmall s hs).trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (card_filter_le ..)) fun k _ _ ↦ pow_nonneg A.positive.le _), ?_⟩
  let s := Finset.univ.erase i.val
  have hu' : u ∈ s := mem_erase.mpr ⟨fun e ↦ hout (e ▸ i.2), mem_univ _⟩
  have hlt := Finset.card_lt_card (filter_ssubset.mpr ⟨u,hu',hout⟩)
  have hlen : s.card = n-1 := by simp [s]
  apply (hsmall s (by simp [s])).trans_lt
  rw [threshold, ← hlen]
  calc
    _ < ∑ k ∈ range ((s.filter (· ∈ C)).card+1), p^(k+1) := by
      rw [sum_range_succ]; exact lt_add_of_pos_right _ (pow_pos A.positive _)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hlt) fun k _ _ ↦ pow_nonneg A.positive.le _

end ProgramEquilibrium.Routing
