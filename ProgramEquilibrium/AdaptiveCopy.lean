module

public import ProgramEquilibrium.AdaptivePrice

/-! # Realizing optimum first-hit matrices by one-call copy policies -/

public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n} {p : ℝ}

/-- The graph-restricted machine implementing a one-call policy. -/
noncomputable def policyProgram (S : Policies G) : Profile G := fun x s ↦
  if s = 0 then (S x).map fun
    | .stop a => .finish a
    | .ask j h r => .call j h (fun b ↦ if r b then 1 else 2)
  else PMF.pure (.finish (decide (s = 1)))

theorem open_policy_program (S : Policies G) : openProfile (policyProgram S) = install S := by
  funext x s
  by_cases h : s = 0
  · simp only [openProfile, policyProgram, install, ite_eq_left h, PMF.map_comp]
    congr 1
    funext cmd
    cases cmd <;> rfl
  · simp [openProfile, policyProgram, install, h, PMF.pure_map]

theorem direct_calls_install (S : Policies G) (x j : Fin n) :
    directCalls (install S) x j = route S x j := by
  let w := fun k ↦ if k = j then (1 : ℝ≥0∞) else 0
  let r := directReward (install S) x w
  have hz (s : ℕ) (hs : s ≠ 0) : occupation (install S) r (.running x s []) = 0 := by
    rw [show occupation (install S) r _ = _ from direct_occupation_step (install S) x s w]
    simp [install, hs]
  rw [directCalls, enter, direct_occupation_step, install]
  simp only [↓reduceIte, avg_map]
  rw [route, PMF.map_apply]
  unfold avg
  apply tsum_congr
  intro z
  cases z with
  | stop a => simp [Plan.neighbor]
  | ask k h reply =>
    have he (b : Bool) := hz (if reply b then 1 else 2) (by split <;> decide)
    dsimp only [r, w] at he
    simp only [returned, he, mul_zero, add_zero, Plan.neighbor]
    split_ifs <;> simp_all

namespace Routing

variable (Q : Routing (Fin n) (p : ℝ))

private noncomputable def choiceLaw (x : Fin n) : PMF (Option (Fin n)) :=
  PMF.ofFintype (fun o ↦ ENNReal.ofReal (o.elim (1 - ∑ j, Q.weight x j) (Q.weight x))) (by
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Q.nonneg _ _), ← ENNReal.ofReal_add]
    · simp
    · exact sub_nonneg.mpr ((Q.row_le x).trans Q.lt_one.le)
    · exact sum_nonneg fun _ _ ↦ Q.nonneg _ _)

private noncomputable def choosePlan (G : Network n) (x : Fin n) : Option (Fin n) → Plan G x :=
  fun o ↦ o.elim (.stop true) fun j ↦
    open Classical in if h : G x j then .ask j h id else .stop true

/-- Choose j with probability Q[x,j] and copy its reply. The residual mass contributes. -/
noncomputable def copyPolicy (G : Network n) : Policies G := fun x ↦
  (Q.choiceLaw x).map (choosePlan G x)

private theorem copyMean (x : Fin n) (f : Plan G x → ℝ) :
    planMean (Q.copyPolicy G) x f =
      (1 - ∑ j, Q.weight x j) * f (.stop true) +
        ∑ j, Q.weight x j * f (choosePlan G x (some j)) := by
  classical
  have hf (z : Plan G x) (o : Option (Fin n)) :
      (if z = choosePlan G x o then Q.choiceLaw x o else 0) ≠ ⊤ := by
    split <;> simp [PMF.apply_ne_top]
  simp only [planMean, copyPolicy, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun o _ ↦ hf _ o), sum_mul]
  rw [sum_comm]
  simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ↓reduceIte, Fintype.sum_option, choiceLaw, PMF.ofFintype_apply,
    Option.elim_none, Option.elim_some, ENNReal.toReal_ofReal (Q.nonneg ..),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((Q.row_le x).trans Q.lt_one.le))]
  rfl

variable (hG : ∀ x j, 0 < Q.weight x j → G x j)

include hG in
private theorem copyMean_of (x : Fin n) (f : Plan G x → ℝ) (v : Fin n → ℝ)
    (hv : ∀ j (h : G x j), f (.ask j h id) = v j) :
    planMean (Q.copyPolicy G) x f =
      (1 - ∑ j, Q.weight x j) * f (.stop true) + ∑ j, Q.weight x j * v j := by
  rw [copyMean]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases h : G x j
  · simp [choosePlan, h, hv]
  · have hz := le_antisymm (le_of_not_gt fun hw ↦ h (hG x j hw)) (Q.nonneg x j)
    simp [hz]

include hG in
theorem route_copy_policy (x j : Fin n) : route (Q.copyPolicy G) x j = ENNReal.ofReal (Q.weight x j) := by
  have he := plan_mean_forward (Q.copyPolicy G) x (fun k ↦ if k = j then 1 else 0)
  rw [Q.copyMean_of hG _ _ (fun k ↦ if k = j then 1 else 0) (fun _ _ ↦ rfl)] at he
  simp only [Plan.forward, Plan.neighbor, Option.elim_none, mul_zero, zero_add,
    mul_ite, mul_one, sum_ite_eq', mem_univ, ↓reduceIte] at he
  rw [he, ENNReal.ofReal_toReal]
  exact PMF.apply_ne_top _ _

include hG in
theorem budget_copy_policy : WithinBudget (Q.copyPolicy G) p := by
  intro x
  simp only [Q.route_copy_policy hG, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Q.nonneg x j)]
  exact ENNReal.ofReal_le_ofReal (Q.row_le x)

include hG in
theorem copy_routing_copy_policy (hp : 0 < p) (hp' : p < 1) :
    copyRouting (Q.copyPolicy G) hp hp' (Q.budget_copy_policy hG) = Q := by
  have hw : copyWeight (Q.copyPolicy G) = Q.weight := by
    funext x j
    unfold copyWeight
    rw [copyMean_of _ hG _ _ (fun k ↦ if k = j then 1 else 0) (fun k _ ↦ by simp [Plan.falseNeighbor])]
    simp [Plan.falseNeighbor, mul_ite]
  cases Q
  unfold copyRouting
  congr

include hG in
theorem cooperates_copy_policy : Cooperates (install (Q.copyPolicy G)) := by
  let S := Q.copyPolicy G
  let f := fun x ↦ (mass (install S) x true).toReal
  have he (x) : f x = 1 - ∑ j, Q.weight x j * (1 - f j) := by
    change (mass (install S) x true).toReal = _
    rw [prob_honest S _ rfl]
    rw [Q.copyMean_of hG x _ f (fun j _ ↦ by simp [Plan.action, f])]
    simp [Plan.action, mul_sub, sum_sub_distrib]
    ring
  intro x
  have : Nonempty (Fin n) := ⟨x⟩
  obtain ⟨z, hz⟩ := Finite.exists_min f
  suffices 1 ≤ f x by
    apply (ENNReal.toReal_eq_one_iff _).mp (le_antisymm _ this)
    simpa [f] using ENNReal.toReal_mono ENNReal.one_ne_top
      ((le_add_self (a := mass (install S) x true) (b := mass (install S) x false)).trans
        (mass_add_le_one _ _))
  apply le_trans _ (hz x)
  by_contra! h
  have hm := Q.weighted_le z (sub_nonneg.mpr h.le) (fun j ↦ sub_le_sub_left (hz j) 1)
  have hlt := mul_lt_of_lt_one_left (sub_pos.mpr h) Q.lt_one
  linarith [he z]

end Routing
/-- Every feasible routing has a one-call implementation attaining its least additive
exposure and its least unanimity price against unrestricted replacement programs. -/
theorem copy_attains_routing [Nonempty (Fin n)] (Q : Routing (Fin n) (p : ℝ))
    (hG : ∀ x j, 0 < Q.weight x j → G x j) (hp : 0 < p) (hp' : p < 1) {b c : ℝ} (hb : 0 < b) :
    let S := Q.copyPolicy G
    let P := openProfile (policyProgram S)
    ExpectedBudget P p ∧ Cooperates P ∧ (∀ x j, directCalls P x j = ENNReal.ofReal (Q.weight x j)) ∧
      (c / b ≤ Routing.leastExposure Q.firstHit → Nash P b c) ∧
      (c / b ≤ Routing.leastUnanimity Q.firstHit → UnanimityNash P b c) := by
  dsimp only
  rw [open_policy_program]
  let S := Q.copyPolicy G
  have hs := Q.budget_copy_policy hG
  have hc := Q.cooperates_copy_policy hG
  have he := Q.copy_routing_copy_policy hG hp hp'
  refine ⟨fun x ↦ by simpa only [direct_calls_install] using hs x, hc,
    fun x j ↦ (direct_calls_install S x j).trans (Q.route_copy_policy hG x j), ?_, ?_⟩
  · intro h
    apply (nash_iff_exposure S hp hp' hs hc hb).mpr
    rw [he]
    exact fun i ↦ h.trans (inf'_le _ (mem_univ i))
  · intro h
    have hN := (sustains_unanimity_iff S hp hp' hs hc hb).mpr (fun i ↦ by
      rw [he]
      exact h.trans (inf'_le _ (mem_univ i)))
    exact ⟨hc.terminates, hN.2.2⟩

/-- The maximum additive price is attained by an actual graph-respecting honest program. -/
theorem adaptive_graph_price_attained [Nonempty (Fin n)] (G : Network n) (hp : 0 < p)
    (hp' : p < 1) : ∃ S : Policies G,
      ExpectedBudget (openProfile (policyProgram S)) p ∧ Cooperates (openProfile (policyProgram S)) ∧
      Nash (openProfile (policyProgram S)) 1 (graphPrice G p) := by
  obtain ⟨Q, hQ, he, _⟩ := Routing.graph_value_attained G
    (by exact_mod_cast hp : 0 < (p : ℝ)) (by exact_mod_cast hp') _ Routing.continuous_least_exposure
  have h := copy_attains_routing Q hQ hp hp' (c := graphPrice G p)
    (by norm_num : (0 : ℝ) < 1)
  exact ⟨_, h.1, h.2.1, h.2.2.2.1 (by simpa using he.le)⟩

theorem adaptive_unanimity_price_attained [Nonempty (Fin n)] (G : Network n) (hp : 0 < p)
    (hp' : p < 1) : ∃ S : Policies G,
      ExpectedBudget (openProfile (policyProgram S)) p ∧ Cooperates (openProfile (policyProgram S)) ∧
      UnanimityNash (openProfile (policyProgram S)) 1 (Routing.graphValue G p Routing.leastUnanimity) := by
  obtain ⟨Q, hQ, he, _⟩ := Routing.graph_value_attained G
    (by exact_mod_cast hp : 0 < (p : ℝ)) (by exact_mod_cast hp') _ Routing.continuous_least_unanimity
  have h := copy_attains_routing Q hQ hp hp' (c := Routing.graphValue G p Routing.leastUnanimity)
    (by norm_num : (0 : ℝ) < 1)
  exact ⟨_, h.1, h.2.1, h.2.2.2.2 (by simpa using he.le)⟩

end ProgramEquilibrium
