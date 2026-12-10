module

public import ProgramEquilibrium.ConvexExposure

/-! # Equality without a spanning cycle for a convex transform with a flat interval -/

@[expose] public section
namespace ProgramEquilibrium.Routing.FlatTransform
open Finset Set

/-- Two disjoint pairs, indexed by their second coordinate. -/
def partner (x : Bool × Bool) := (!x.1, x.2)

@[simp] private theorem partner_partner (x : Bool × Bool) : partner (partner x) = x := by
  simp [partner]

@[simp] private theorem partner_ne (x : Bool × Bool) : partner x ≠ x := by
  rcases x with ⟨_ | _, y⟩ <;> decide +revert

variable {p : ℝ} (hp : 0 < p) (hp' : p < 1)

/-- With probability p move to the other member of the pair, otherwise stop. -/
noncomputable def pairs : ProgramEquilibrium.Routing (Bool × Bool) p where
  weight x j := if j = partner x then p else 0
  nonneg _ _ := by split <;> positivity
  row_le _ := by simp
  positive := hp
  lt_one := hp'

private theorem hits (x i : Bool × Bool) :
    (pairs hp hp').firstHit x i = if x = i then 1 else if partner x = i then p else 0 := by
  let h := fun y ↦ if y = i then (1 : ℝ) else if partner y = i then p else 0
  have he := (pairs hp hp').first_hit_unique i h (by
    funext y
    simp only [hitStep, pairs, h, ite_mul, zero_mul, sum_ite_eq', partner_partner]
    split_ifs <;> simp_all)
  exact (congrFun he x).symm

private theorem column (g : ℝ → ℝ) (hg : g 0 = 0) (i : Bool × Bool) :
    (pairs hp hp').aggregate g i = g p := by
  unfold aggregate
  rw [sum_eq_single (partner i)]
  · simp [hits hp hp']
  · intro j hj hji
    have : partner j ≠ i := fun h ↦ hji (by simpa using congrArg partner h)
    simp [hits hp hp', ne_of_mem_erase hj, this, hg]
  · simp

/-- The hinge ignores every geometric comparison point after the first. -/
def hinge (p u : ℝ) := max (u - p^2) 0

/-- Every column on the two pairs reaches the convex bound for the nondecreasing hinge,
although no full-budget spanning cycle realizes this routing. -/
theorem equality_without_cycle :
    ConvexOn ℝ (Icc 0 p) (hinge p) ∧ MonotoneOn (hinge p) (Icc 0 p) ∧ hinge p 0 = 0 ∧
    (∀ i, (pairs hp hp').aggregate (hinge p) i = p - p^2) ∧
    cycleAggregate (hinge p) p 4 = p - p^2 ∧ ¬ ∃ σ, (pairs hp hp').OnCycle σ := by
  have h₂ : p^2 < p := by simpa [sq] using mul_lt_mul_of_pos_left hp' hp
  have h₃ : p^3 ≤ p^2 := pow_le_pow_of_le_one hp.le hp'.le (by decide)
  have h0 : hinge p 0 = 0 := by simp [hinge, sq_nonneg]
  have hval : hinge p p = p - p^2 := max_eq_left (sub_nonneg.mpr h₂.le)
  refine ⟨((convexOn_id (convex_Icc 0 p)).sub (concaveOn_const _ (convex_Icc 0 p))).sup
    (convexOn_const _ (convex_Icc 0 p)), fun x _ y _ h ↦ max_le_max (sub_le_sub_right h _) le_rfl,
    h0, fun i ↦ (column hp hp' _ h0 i).trans hval, ?_, ?_⟩
  · simp [cycleAggregate, sum_range_succ, hinge, max_eq_left (sub_nonneg.mpr h₂.le),
      max_eq_right (sub_nonpos.mpr h₃)]
  · rintro ⟨σ, hσ⟩
    have h := (pairs hp hp').aggregate_on_cycle hσ (false, false) id
    rw [column hp hp' _ rfl] at h
    simp [cycleAggregate, sum_range_succ] at h
    linarith [pow_pos hp 2, pow_pos hp 3]

end ProgramEquilibrium.Routing.FlatTransform
