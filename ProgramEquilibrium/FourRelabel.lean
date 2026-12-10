module

public import ProgramEquilibrium.FourPrices

/-! # Monotonicity of the four-player price under a relabelled graph inclusion -/

@[expose] public section
namespace ProgramEquilibrium.FourCensus
open Finset

theorem price_le_of_embedding {g m : ℕ} (e : Equiv.Perm (Fin 4))
    (he : ∀ x j, network g x j → network m (e x) (e j)) : price g ≤ price m := by
  obtain ⟨Q,hQ,hv,_⟩ := Routing.graph_value_attained (network g) (p := (1/2 : ℝ))
    (by norm_num) (by norm_num) _ Routing.continuous_least_exposure
  let R : Routing (Fin 4) (1/2 : ℝ) := {
    weight := fun x j ↦ Q.weight (e.symm x) (e.symm j)
    positive := Q.positive
    lt_one := Q.lt_one
    nonneg := fun x j ↦ Q.nonneg _ _
    row_le := fun x ↦ (e.symm.sum_comp (Q.weight (e.symm x))).le.trans (Q.row_le _) }
  have hR (x j) (h : 0 < R.weight x j) : network m x j := by
    simpa using he _ _ (hQ _ _ h)
  have hh (i) : (fun x ↦ Q.firstHit (e.symm x) (e.symm i)) = fun x ↦ R.firstHit x i := by
    apply R.first_hit_unique
    funext x
    by_cases hx : x = i
    · subst x; simp [Routing.hitStep]
    · rw [Q.first_hit_of_ne (fun h ↦ hx (e.symm.injective h))]
      simp only [Routing.hitStep,ite_eq_right hx,R]
      exact e.symm.sum_comp (fun j ↦ Q.weight (e.symm x) j * Q.firstHit j (e.symm i))
  obtain ⟨_,_,_,hub⟩ := Routing.graph_value_attained (network m) (p := (1/2 : ℝ))
    (by norm_num) (by norm_num) _ Routing.continuous_least_exposure
  rw [price,graphPrice,hv]
  refine le_trans ?_ (hub R hR)
  apply le_inf'
  intro i _
  apply le_trans (inf'_le _ (mem_univ (e.symm i)))
  change Q.exposure (e.symm i) ≤ R.exposure i
  have heq := e.symm.sum_comp (fun x ↦ Q.firstHit x (e.symm i))
  simp only [hh] at heq
  have h1 := sum_erase_add univ (fun x ↦ R.firstHit x i) (mem_univ i)
  have h2 := sum_erase_add univ (fun x ↦ Q.firstHit x (e.symm i)) (mem_univ (e.symm i))
  simp only [Routing.first_hit_self] at h1 h2
  unfold Routing.exposure
  linarith only [h1,h2,heq]

end ProgramEquilibrium.FourCensus
