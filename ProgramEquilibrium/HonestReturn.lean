module

public import ProgramEquilibrium.Continuation
public import ProgramEquilibrium.Game
public import ProgramEquilibrium.FirstHit

/-!
# First-step equations for an honest player

Only the current player's code needs to be honest. Every other root action law is the
operational law of the actual installed profile, including any unilateral replacement.
-/

@[expose] public section
namespace ProgramEquilibrium

open scoped ENNReal
variable {n : ℕ} {G : Network n} {x : Fin n}

/-- Mass of a requested action conditional on a pure contingent plan. -/
def Plan.action {R : Type*} [Zero R] [One R] [Add R] (m : Fin n → Bool → R) (a : Bool) :
    Plan G x → R
  | .stop b => if a = b then 1 else 0
  | .ask j _ reply =>
    (if a = reply false then m j false else 0) + (if a = reply true then m j true else 0)

private theorem resume_reply (S : Policies G) (P : Profile (OpenCalls n)) (hx : P x = install S x)
    (b a : Bool) : resultMass P (.running x (if b then 1 else 2) []) a =
      if a = b then 1 else 0 := by
  rw [result_mass_step, step, hx]
  cases b <;> simp [install, PMF.pure_map, dispatch]

/-- First-step split for an honest invocation, followed by its actual reply continuation. -/
theorem mass_honest (S : Policies G) (P : Profile (OpenCalls n)) (hx : P x = install S x)
    (a : Bool) : mass P x a = avg (S x) (Plan.action (mass P) a) := by
  rw [← result_mass_enter, result_mass_step, enter, step, hx, install]
  simp only [↓reduceIte, avg_map]
  congr 1
  funext z
  cases z with
  | stop b => simp [dispatch, Plan.action]
  | ask j h r =>
    let st : List (Frame n) := [(x, fun b ↦ if r b then 1 else 2)]
    change resultMass P (graft st (enter j [])) a = _
    rw [result_mass_graft]
    simp only [returned, result_mass_enter, st, resumeCallers, resume_reply S P hx, mul_ite,
      mul_one, mul_zero, Plan.action]

/-- Finite plan weights range over a stop action or an edge together with a Boolean reply. -/
noncomputable instance : Fintype (Plan G x) := by
  classical
  let e : (Bool ⊕ ({j // G x j} × (Bool → Bool))) ≃ Plan G x := {
    toFun z := match z with
      | .inl b => .stop b
      | .inr (⟨j, h⟩, r) => .ask j h r
    invFun z := match z with
      | .stop b => .inl b
      | .ask j h r => .inr (⟨j, h⟩, r)
    left_inv := fun z ↦ by cases z <;> rfl
    right_inv := fun z ↦ by cases z <;> rfl }
  exact Fintype.ofEquiv _ e

/-- Real expected value of a function of the honest player's freshly sampled plan. -/
noncomputable def planMean (S : Policies G) (x : Fin n) (f : Plan G x → ℝ) : ℝ :=
  ∑ z, (S x z).toReal * f z

theorem plan_mean_const (S : Policies G) (x : Fin n) (u : ℝ) : planMean S x (fun _ ↦ u) = u := by
  have hu := congrArg ENNReal.toReal (S x).tsum_coe
  rw [tsum_fintype, ENNReal.toReal_sum (fun z _ ↦ (S x).apply_ne_top z), ENNReal.toReal_one] at hu
  simp [planMean, ← Finset.sum_mul, hu]

theorem mass_ne_top (P : Profile G) (i : Fin n) (a : Bool) : mass P i a ≠ ∞ := by
  have h := mass_add_le_one P i
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  apply le_trans _ h
  cases a <;> simp

/-- Real-valued form of the operational action equation, valid for divergent replacements. -/
theorem prob_honest (S : Policies G) (P : Profile (OpenCalls n)) (hx : P x = install S x)
    (a : Bool) : (mass P x a).toReal = planMean S x (Plan.action (fun j b ↦ (mass P j b).toReal) a) := by
  rw [mass_honest S P hx a, avg, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro z _
    rw [ENNReal.toReal_mul]
    congr 1
    cases z with
    | stop b => by_cases h : a = b <;> simp [Plan.action, h]
    | ask j h r =>
      cases hf : r false <;> cases ht : r true <;> cases a <;>
        simp [Plan.action, hf, ht, ENNReal.toReal_add (mass_ne_top P j false) (mass_ne_top P j true)]
  · intro z _
    apply ENNReal.mul_ne_top (S x |>.apply_ne_top z)
    cases z with
    | stop b => by_cases h : a = b <;> simp [Plan.action, h]
    | ask j h r =>
      cases hf : r false <;> cases ht : r true <;> cases a <;>
        simp [Plan.action, hf, ht, mass_ne_top]

/-- Reward collected at the chosen neighbor, with zero reward for a stopping plan. -/
def Plan.forward (f : Fin n → ℝ) (z : Plan G x) : ℝ := z.neighbor.elim 0 f

theorem plan_mean_forward (S : Policies G) (x : Fin n) (f : Fin n → ℝ) :
    planMean S x (Plan.forward f) = ∑ j, (route S x j).toReal * f j := by
  classical
  have hr (j : Fin n) : (route S x j).toReal =
      ∑ z, if some j = z.neighbor then (S x z).toReal else 0 := by
    rw [route, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp
    · intro z _
      split_ifs <;> simp [(S x).apply_ne_top]
  simp_rw [hr, Finset.sum_mul]
  rw [Finset.sum_comm, planMean]
  apply Finset.sum_congr rfl
  intro z _
  cases z <;> simp [Plan.forward, Plan.neighbor, ite_mul]

/-- The substochastic real routing matrix of a budgeted profile. -/
noncomputable def routing (S : Policies G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) : Routing (Fin n) (p : ℝ) where
  weight i j := (route S i j).toReal
  nonneg _ _ := ENNReal.toReal_nonneg
  positive := by exact_mod_cast hp
  lt_one := by exact_mod_cast hp'
  row_le i := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hs i)
    have hfin (j : Fin n) : route S i j ≠ ∞ := ((S i).map Plan.neighbor).apply_ne_top (some j)
    rw [ENNReal.toReal_sum (fun j _ ↦ hfin j),
      ENNReal.toReal_ofReal (by exact_mod_cast hp.le)] at h
    exact h

/-- Missing return mass, in real units, is the probability of divergence. -/
noncomputable def divergence (P : Profile G) (i : Fin n) : ℝ :=
  1 - ((mass P i false).toReal + (mass P i true).toReal)

theorem divergence_eq_zero_iff (P : Profile G) (i : Fin n) :
    divergence P i = 0 ↔ mass P i false + mass P i true = 1 := by
  rw [divergence, sub_eq_zero, eq_comm (a := (1 : ℝ)),
    ← ENNReal.toReal_add (mass_ne_top P i false) (mass_ne_top P i true), ENNReal.toReal_eq_one_iff]

theorem divergence_honest (S : Policies G) (P : Profile (OpenCalls n)) (hx : P x = install S x) :
    divergence P x = ∑ j, (route S x j).toReal * divergence P j := by
  rw [← plan_mean_forward, divergence, prob_honest S P hx false, prob_honest S P hx true]
  calc
    _ = planMean S x (fun z ↦ 1 - (Plan.action (fun j b ↦ (mass P j b).toReal) false z +
          Plan.action (fun j b ↦ (mass P j b).toReal) true z)) := by
      nth_rw 1 [← plan_mean_const S x 1]
      simp [planMean, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = _ := by
      congr 1
      funext z
      cases z with
      | stop b => cases b <;> simp [Plan.action, Plan.forward, Plan.neighbor]
      | ask j h r =>
        cases hf : r false <;> cases ht : r true <;>
          simp [Plan.action, Plan.forward, Plan.neighbor, divergence, hf, ht, add_comm]

/-- A function harmonic outside a single vertex factors through the first-hit column there. -/
theorem Routing.eq_first_hit_mul {V : Type*} [Fintype V] [DecidableEq V] {p : ℝ}
    (Q : Routing V p) (i : V) (f : V → ℝ)
    (h : ∀ x, x ≠ i → f x = ∑ j, Q.weight x j * f j) (x : V) :
    f x = Q.firstHit x i * f i := by
  let g j := f j + Q.firstHit j i * (1 - f i)
  have hg := Q.first_hit_unique i g (by
    funext j
    by_cases hj : j = i
    · subst j
      simp [Routing.hitStep, g]
    · simp only [Routing.hitStep, ite_eq_right hj, g, mul_add, Finset.sum_add_distrib,
        ← mul_assoc, ← Finset.sum_mul, ← h j hj, ← Q.first_hit_of_ne hj])
  have := congrFun hg x
  dsimp [g] at this
  linarith

/-- At each honest root, a divergent run must first hit the replacement. Its suspended callers
then wait with exactly the replacement's standalone probability of divergence. -/
theorem divergence_replace_eq_first_hit (S : Policies G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (i : Fin n) (d : Program (OpenCalls n) i) (x : Fin n) :
    divergence (replace (install S) i d) x =
      (routing S hp hp' hs).firstHit x i * divergence (replace (install S) i d) i := by
  apply Routing.eq_first_hit_mul
  intro j hj
  exact divergence_honest S _ (Function.update_of_ne hj d (install S))

/-- Almost-sure termination of the deviator's own root is necessary and sufficient for admission. -/
theorem admissible_iff_root (S : Policies G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hs : WithinBudget S p) (i : Fin n) (d : Program (OpenCalls n) i) :
    let P := replace (install S) i d
    Admissible (install S) i d ↔ mass P i false + mass P i true = 1 := by
  refine ⟨fun h ↦ h i, fun h x ↦ ?_⟩
  apply (divergence_eq_zero_iff _ x).mp
  rw [divergence_replace_eq_first_hit S hp hp' hs i d x, (divergence_eq_zero_iff _ i).mpr h,
    mul_zero]

end ProgramEquilibrium
