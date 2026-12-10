module

public import ProgramEquilibrium.Exposure
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cycle rigidity for sharp first-hit exposure

Under equality, any deterministic selection from the positive edges has a single orbit.
Changing one selected edge must preserve surjectivity, forcing every selection to agree.
-/

@[expose] public section
namespace ProgramEquilibrium.Routing

open Finset Function

variable {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ} (Q : Routing V p)

/-- The entire query budget is spent on the successor in a single spanning cycle. -/
def OnCycle (σ : Equiv.Perm V) : Prop :=
  σ.IsCycleOn Set.univ ∧ ∀ x y, Q.weight x y = if y = σ x then p else 0

private theorem reaches_of_coverage_eq (f : V → V) (hf : ∀ x, 0 < Q.weight x (f x))
    (s : Finset V) (x : V) (he : Q.coverage s x = geom p s.card) {y : V} (hy : y ∈ s) :
    ∃ k : ℕ, f^[k] x = y := by
  induction s using Finset.strongInduction generalizing x with | H s ih =>
  have hx : x ∈ s := by
    by_contra h
    exact (Q.coverage_lt_of_not_mem ⟨y, hy⟩ h).ne he
  by_cases hxy : y = x
  · exact ⟨0, hxy.symm⟩
  obtain ⟨k, hk⟩ := ih _ (erase_ssubset hx) (f x)
    ((Q.coverage_erase_eq hx he).1 _ (hf x)) (mem_erase.mpr ⟨hxy, hy⟩)
  exact ⟨k + 1, hk⟩

/-- At aggregate equality every row is full and all positive edges form a spanning cycle. -/
theorem exists_on_cycle_of_sum_eq (hn : 2 ≤ Fintype.card V)
    (he : ∑ i, Q.exposure i = Fintype.card V * threshold (Fintype.card V) p) :
    ∃ σ, Q.OnCycle σ := by
  classical
  have hs := (Q.sum_exposure_eq_iff (by omega)).mp he
  have hfull (x : V) : ∑ y, Q.weight x y = p := by
    have hc := card_erase_add_one (mem_univ x)
    rw [card_univ] at hc
    exact (Q.coverage_erase_eq (mem_univ x) (hs x)).2 (card_pos.mp (by omega))
  have hpos (x : V) : ∃ y, 0 < Q.weight x y := by
    by_contra! h
    exact Q.positive.not_ge ((hfull x) ▸ sum_nonpos fun y _ ↦ h y)
  choose f hf using hpos
  have orbit (g : V → V) (hg : ∀ x, 0 < Q.weight x (g x)) (x y : V) :
      ∃ k : ℕ, g^[k] x = y :=
    reaches_of_coverage_eq Q g hg univ x (hs x) (mem_univ y)
  have surj (g : V → V) (hg : ∀ x, 0 < Q.weight x (g x)) : Surjective g := by
    intro x
    obtain ⟨k, hk⟩ := orbit g hg (g x) x
    exact ⟨g^[k] x, (iterate_succ_apply' g k x).symm.trans hk⟩
  have hfbij := (surj f hf).bijective_of_finite
  let σ := Equiv.ofBijective f hfbij
  refine ⟨σ, ⟨σ.bijective.bijOn_univ, ?_⟩, ?_⟩
  · intro x _ y _
    obtain ⟨k, hk⟩ := orbit f hf x y
    exact ⟨k, by rw [zpow_natCast]; exact hk⟩
  · intro x
    have hoff (y : V) (hy : y ≠ f x) : Q.weight x y = 0 := by
      by_contra h
      let g := update f x y
      have hg (z : V) : 0 < Q.weight z (g z) := by
        by_cases hz : z = x
        · subst z
          simpa [g] using lt_of_le_of_ne (Q.nonneg x y) (Ne.symm h)
        · simpa [g, update_of_ne hz] using hf z
      obtain ⟨z, hz⟩ := surj g hg (f x)
      by_cases hzx : z = x
      · subst z
        exact hy (by simpa [g] using hz)
      · exact hzx (hfbij.1 (by simpa [g, update_of_ne hzx] using hz))
    have hsingle : ∑ y, Q.weight x y = Q.weight x (f x) :=
      sum_eq_single _ (fun y _ hy ↦ hoff y hy) (by simp)
    intro y
    change Q.weight x y = if y = f x then p else 0
    split_ifs with h
    · exact h ▸ hsingle.symm.trans (hfull x)
    · exact hoff y h

/-- On a spanning cycle, the first-hit probability at forward distance k is exactly p^k. -/
theorem first_hit_cycle_predecessor {σ : Equiv.Perm V} (hσ : Q.OnCycle σ) (i : V)
    {k : ℕ} (hk : k < Fintype.card V) : Q.firstHit ((σ⁻¹ ^ k) i) i = p ^ k := by
  have hcy : (σ⁻¹).IsCycleOn (↑(univ : Finset V) : Set V) := by simpa using hσ.1.inv
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : (σ⁻¹ ^ (k + 1)) i ≠ i := by
      intro h
      have hd := (hcy.pow_apply_eq (mem_univ i)).mp h
      exact hk.not_ge (Nat.le_of_dvd (Nat.succ_pos _) hd)
    rw [Q.first_hit_of_ne hne]
    simp only [hσ.2, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [pow_succ' σ⁻¹, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
      pow_succ' p]
    exact congrArg (p * ·) (ih (by omega))

/-- Every column attains the price when the common route follows a spanning cycle. -/
theorem exposure_of_on_cycle {σ : Equiv.Perm V} (hσ : Q.OnCycle σ) (i : V) :
    Q.exposure i = threshold (Fintype.card V) p := by
  have hcy : (σ⁻¹).IsCycleOn (↑(univ : Finset V) : Set V) := by simpa using hσ.1.inv
  let predAt (k : Fin (Fintype.card V)) := (σ⁻¹ ^ (k : ℕ)) i
  have hb : Bijective predAt := by
    constructor
    · intro a b hab
      exact Fin.ext (hcy.injOn_pow_apply (mem_univ i) a.isLt b.isLt hab)
    · intro j
      obtain ⟨k, hk, h⟩ := hcy.exists_pow_eq (mem_univ i) (mem_univ j)
      exact ⟨⟨k, hk⟩, h⟩
  have hcol : ∑ x, Q.firstHit x i = geom p (Fintype.card V) := calc
    _ = ∑ k, Q.firstHit (predAt k) i := (hb.sum_comp _).symm
    _ = ∑ k : Fin (Fintype.card V), p ^ (k : ℕ) :=
      sum_congr rfl fun k _ ↦ Q.first_hit_cycle_predecessor hσ i k.isLt
    _ = _ := Fin.sum_univ_eq_sum_range _ _
  have : Nonempty V := ⟨i⟩
  rw [exposure, sum_erase_eq_sub (mem_univ i), Q.first_hit_self, hcol,
    geom_eq_threshold_add_one Fintype.card_pos, add_sub_cancel_right]

/-- The aggregate first-hit bound is sharp precisely for a full-budget spanning cycle. -/
theorem sum_exposure_eq_iff_on_cycle (hn : 2 ≤ Fintype.card V) :
    ∑ i, Q.exposure i = Fintype.card V * threshold (Fintype.card V) p ↔
      ∃ σ, Q.OnCycle σ := by
  refine ⟨Q.exists_on_cycle_of_sum_eq hn, ?_⟩
  rintro ⟨σ, hσ⟩
  simp [Q.exposure_of_on_cycle hσ, nsmul_eq_mul]

/-- Critical exposure is feasible on a directed network precisely when it contains a spanning
cycle. Support is restricted only at positive entries. The statement also permits extra loops. -/
theorem exists_critical_routing_iff (E : V → V → Prop) (hn : 2 ≤ Fintype.card V)
    (hp : 0 < p) (hp' : p < 1) :
    (∃ Q : Routing V p, (∀ x y, 0 < Q.weight x y → E x y) ∧
      ∀ i, threshold (Fintype.card V) p ≤ Q.exposure i) ↔
    ∃ σ : Equiv.Perm V, σ.IsCycleOn Set.univ ∧ ∀ x, E x (σ x) := by
  constructor
  · rintro ⟨Q, hE, he⟩
    have hsum := sum_le_sum fun i (_ : i ∈ @univ V _) ↦ he i
    simp only [sum_const, card_univ, nsmul_eq_mul] at hsum
    obtain ⟨σ, hσ⟩ := Q.exists_on_cycle_of_sum_eq hn ((Q.sum_exposure_le (by omega)).antisymm hsum)
    exact ⟨σ, hσ.1, fun x ↦ hE _ _ (by simpa [hσ.2] using hp)⟩
  · rintro ⟨σ, hσ, hE⟩
    let Q : Routing V p := {
      weight := fun x y ↦ if y = σ x then p else 0
      nonneg := fun x y ↦ by split <;> positivity
      row_le := fun x ↦ by simp
      positive := hp
      lt_one := hp' }
    have hc : Q.OnCycle σ := ⟨hσ, fun _ _ ↦ rfl⟩
    refine ⟨Q, ?_, fun i ↦ (Q.exposure_of_on_cycle hc i).ge⟩
    intro x y hy
    by_cases h : y = σ x
    · exact h ▸ hE x
    · simp [Q, h] at hy

end ProgramEquilibrium.Routing
