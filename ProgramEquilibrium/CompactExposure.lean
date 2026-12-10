module

public import ProgramEquilibrium.CycleRouting
public import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Attainment of maximum mean first-hit exposure on a fixed network -/

@[expose] public section
namespace ProgramEquilibrium

namespace Routing

open Finset Set
variable {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ}

/-- Mean off-diagonal first-hit column sum. -/
noncomputable def meanExposure (Q : Routing V p) : ℝ := (∑ i, Q.exposure i) / Fintype.card V

theorem le_mean_exposure (Q : Routing V p) (hn : 0 < Fintype.card V) {c : ℝ}
    (h : ∀ i, c ≤ Q.exposure i) : c ≤ Q.meanExposure := by
  apply (le_div_iff₀ (by exact_mod_cast hn : 0 < (Fintype.card V : ℝ))).mpr
  simpa [mul_comm c, nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ ↦ h i

theorem mean_exposure_le (Q : Routing V p) (hn : 0 < Fintype.card V) :
    Q.meanExposure ≤ threshold (Fintype.card V) p := by
  apply (div_le_iff₀ (by exact_mod_cast hn : 0 < (Fintype.card V : ℝ))).mpr
  simpa [mul_comm] using Q.sum_exposure_le hn

theorem exists_on_cycle_of_mean_eq (Q : Routing V p) (hn : 2 ≤ Fintype.card V)
    (h : Q.meanExposure = threshold (Fintype.card V) p) : ∃ σ, Q.OnCycle σ := by
  apply Q.exists_on_cycle_of_sum_eq hn
  have hpos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
  simpa [mul_comm] using (div_eq_iff hpos.ne').mp h

private abbrev KernelPair (V : Type*) :=
  (V → V → Icc (0 : ℝ) 1) × (V → V → Icc (0 : ℝ) 1)

private def feasible (E : V → V → Prop) (p : ℝ) : Set (KernelPair V) :=
  {A | (∀ x, ∑ j, (A.1 x j : ℝ) ≤ p) ∧ (∀ x j, ¬ E x j → (A.1 x j : ℝ) = 0) ∧
    ∀ x i, (A.2 x i : ℝ) = if x = i then 1 else ∑ j, (A.1 x j : ℝ) * (A.2 j i : ℝ)}

private theorem feasible_compact (E : V → V → Prop) :
    IsCompact (feasible E p) := by
  apply IsClosed.isCompact
  simp only [feasible, ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun x ↦ isClosed_le (continuous_finsetSum _ fun _ _ ↦ by fun_prop)
    continuous_const).inter
    ((isClosed_iInter fun x ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_eq (by fun_prop) continuous_const).inter (isClosed_iInter fun x ↦
        isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) ?_))
  by_cases h : x = i
  · simpa [h] using (continuous_const : Continuous (fun _ : KernelPair V ↦ (1 : ℝ)))
  · simp only [h, ↓reduceIte]
    exact continuous_finsetSum _ fun _ _ ↦ by fun_prop

private noncomputable def kernelPair (Q : Routing V p) : KernelPair V :=
  (fun x j ↦ ⟨Q.weight x j, Q.nonneg x j,
    ((single_le_sum (fun k _ ↦ Q.nonneg x k) (mem_univ j)).trans (Q.row_le x)).trans Q.lt_one.le⟩,
   fun x i ↦ ⟨Q.firstHit x i, Q.first_hit_mem x i⟩)

private theorem kernelPair_mem (Q : Routing V p) {E : V → V → Prop}
    (hE : ∀ x j, 0 < Q.weight x j → E x j) : Q.kernelPair ∈ feasible E p := by
  refine ⟨Q.row_le, fun x j hn ↦ ?_, Q.first_hit_eq⟩
  exact le_antisymm (le_of_not_gt fun h ↦ hn (hE x j h)) (Q.nonneg x j)

/-- Every continuous score of the first-hit matrix attains a maximum on supported routings. -/
theorem exists_max_hit_score (E : V → V → Prop) (hp : 0 < p) (hp' : p < 1)
    (score : (V → V → ℝ) → ℝ) (hs : Continuous score) :
    ∃ Q : Routing V p, (∀ x j, 0 < Q.weight x j → E x j) ∧
      ∀ R : Routing V p, (∀ x j, 0 < R.weight x j → E x j) →
        score R.firstHit ≤ score Q.firstHit := by
  let value := fun A : KernelPair V ↦ score (fun x i ↦ A.2 x i)
  let Z : Routing V p := ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun _ ↦ by simpa using hp.le, hp, hp'⟩
  have hZ : Z.kernelPair ∈ feasible E p :=
    Z.kernelPair_mem fun _ _ h ↦ False.elim (lt_irrefl _ h)
  have hcont : Continuous value := hs.comp (by fun_prop)
  obtain ⟨A, hA, hmax⟩ := (feasible_compact E).exists_isMaxOn ⟨_, hZ⟩ hcont.continuousOn
  let Q : Routing V p :=
    ⟨fun x j ↦ A.1 x j, fun x j ↦ (A.1 x j).property.1, hA.1, hp, hp'⟩
  have hH (i x : V) : (A.2 x i : ℝ) = Q.firstHit x i := by
    apply congrFun (Q.first_hit_unique i (fun j ↦ A.2 j i) ?_) x
    funext j
    exact (hA.2.2 j i).symm
  have he : value A = score Q.firstHit := congrArg score (funext fun x ↦ funext fun i ↦ hH i x)
  refine ⟨Q, fun x j h ↦ ?_, fun R hR ↦ ?_⟩
  · by_contra hn
    exact h.ne' (hA.2.1 x j hn)
  · rw [← he]
    exact hmax (R.kernelPair_mem hR)

/-- A graph-supported routing maximizes mean exposure. The routing weights and first-hit
matrices lie in a closed subset of a compact cube. The first-hit equations determine the matrix. -/
theorem exists_max_mean_exposure (E : V → V → Prop) (hp : 0 < p) (hp' : p < 1) :
    ∃ Q : Routing V p, (∀ x j, 0 < Q.weight x j → E x j) ∧
      ∀ R : Routing V p, (∀ x j, 0 < R.weight x j → E x j) → R.meanExposure ≤ Q.meanExposure := by
  apply exists_max_hit_score E hp hp' (fun H ↦ (∑ i, ∑ x ∈ univ.erase i, H x i) / Fintype.card V)
  fun_prop

end Routing

end ProgramEquilibrium
