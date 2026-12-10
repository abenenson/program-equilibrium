module

public import ProgramEquilibrium.TriangleRecovery

/-! # Strict detection loss when a cyclic policy sometimes calls both peers -/

@[expose] public section
namespace ProgramEquilibrium.BranchingTriangle
open Finset Recovery
open TriangleRecovery (next)
open scoped ENNReal

/-- Probabilities of selecting just the successor or both peers. -/
structure Draw where
  a : ℝ
  s : ℝ
  single_nonneg : 0 ≤ a
  both_nonneg : 0 ≤ s
  subcritical : a + 2*s < 1

namespace Draw
variable (d : Draw)

/-- The expected number of direct calls in all-honest play. -/
def p := d.a + 2*d.s

theorem stop_nonneg : 0 ≤ 1-d.a-d.s := by linarith [d.both_nonneg,d.subcritical]

/-- Draw the stop, single-call or two-call branch, respectively. -/
noncomputable def draw : PMF (Fin 3) :=
  PMF.ofFintype ![ENNReal.ofReal (1-d.a-d.s), ENNReal.ofReal d.a, ENNReal.ofReal d.s] (by
    rw [Fin.sum_univ_three]
    change ENNReal.ofReal _ + ENNReal.ofReal _ + ENNReal.ofReal _ = 1
    rw [← ENNReal.ofReal_add d.stop_nonneg d.single_nonneg,
      ← ENNReal.ofReal_add (add_nonneg d.stop_nonneg d.single_nonneg) d.both_nonneg]
    ring_nf
    simp)

/-- Terminal states retain a single answer bit. -/
def terminal (b : Bool) : ℕ := if b then 1 else 2

/-- First instruction on each of the three possible draws. -/
def commands (x : Fin 3) : Fin 3 → Instruction (OpenCalls 3) x
  | 0 => .finish true
  | 1 => .call (next x) trivial terminal
  | 2 => .call (next x) trivial (fun b ↦ if b then 3 else 4)

/-- On a two-peer draw, both replies are awaited, even when the first reply is D.
States 3 and 4 remember the first reply while calling the second peer. -/
noncomputable def programs : OpenProfile 3 := fun x state ↦ match state with
  | 0 => d.draw.map (commands x)
  | 1 => PMF.pure (.finish true)
  | 2 => PMF.pure (.finish false)
  | 3 => PMF.pure (.call (next (next x)) trivial terminal)
  | _+4 => PMF.pure (.call (next (next x)) trivial (fun _ ↦ 2))

private theorem avg_draw (f : Fin 3 → ℝ≥0∞) : avg d.draw f =
    ENNReal.ofReal (1-d.a-d.s)*f 0 + ENNReal.ofReal d.a*f 1 + ENNReal.ofReal d.s*f 2 := by
  simp [avg,draw,tsum_fintype,Fin.sum_univ_three]

private theorem dispatch_call (P : OpenProfile 3) {x : Fin 3} (j : Fin 3) (k : Bool → ℕ) (b) :
    resultMass P (dispatch [] (.call (G := OpenCalls 3) (i := x) j trivial k)) b =
      mass P j false * resultMass P (.running x (k false) []) b +
      mass P j true * resultMass P (.running x (k true) []) b :=
  result_mass_graft P [(x,k)] b (enter j [])

private theorem equations (P : OpenProfile 3) {x} (hx : P x = d.programs x) :
    let y := next x
    let z := next y
    let m := fun j b ↦ (mass P j b).toReal
    m x true = 1-d.a-d.s + d.a*m y true + d.s*(m y true*m z true) ∧
    m x false = d.a*m y false +
      d.s*(m y false*(m z false+m z true) + m y true*m z false) := by
  have finish (b k : Bool) : resultMass P (.running x (terminal k) []) b =
      if b = k then 1 else 0 := by
    rw [result_mass_step]
    cases k <;> simp [step,hx,programs,terminal,avg_map,avg_pure,dispatch]
  have second (k b : Bool) : resultMass P (.running x (if k then 3 else 4) []) b =
      mass P (next (next x)) false * (if b = false then 1 else 0) +
      mass P (next (next x)) true * (if b = k then 1 else 0) := by
    have h₂ := finish b false
    change resultMass P (.running x 2 []) b = _ at h₂
    rw [result_mass_step]
    cases k <;> simp [step,hx,programs,avg_map,avg_pure,dispatch_call,finish,h₂]
  have step₀ (b) := result_mass_step P (enter x []) b
  simp only [enter,step,hx,programs,avg_map,d.avg_draw,commands,dispatch_call] at step₀
  have h₁ (b) : resultMass P (.running x 1 []) b = _ := finish b true
  have h₂ (b) : resultMass P (.running x 2 []) b = _ := finish b false
  have h₃ (b) : resultMass P (.running x 3 []) b = _ := second true b
  have h₄ (b) : resultMass P (.running x 4 []) b = _ := second false b
  have start (b) : resultMass P (.running x 0 []) b = mass P x b := result_mass_enter P x b
  have fadd {u v : ℝ≥0∞} (hu : u ≠ ⊤) (hv : v ≠ ⊤) : u+v ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hu,hv⟩
  simp only [start] at step₀
  constructor
  · have he := step₀ true
    simp [dispatch,terminal,h₁,h₂,h₃,h₄] at he
    simpa (disch := solve_by_elim (maxDepth := 16) [fadd, ENNReal.mul_ne_top,
      ENNReal.ofReal_ne_top, mass_ne_top]) only [ENNReal.toReal_add,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal d.stop_nonneg,
      ENNReal.toReal_ofReal d.single_nonneg, ENNReal.toReal_ofReal d.both_nonneg]
      using congrArg ENNReal.toReal he
  · have he := step₀ false
    simp [dispatch,terminal,h₁,h₂,h₃,h₄] at he
    simpa (disch := solve_by_elim (maxDepth := 16) [fadd, ENNReal.mul_ne_top,
      ENNReal.ofReal_ne_top, mass_ne_top]) only [ENNReal.toReal_add,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal d.single_nonneg, ENNReal.toReal_ofReal d.both_nonneg]
      using congrArg ENNReal.toReal he

/-- A subcritical two-child recursion has no deficit at its least-valued root. -/
private theorem all_one (v : Fin 3 → ℝ) (hv : ∀ x, v x ∈ Set.Icc 0 1)
    (he : ∀ x, v x = 1 ∨ v x = 1-d.a-d.s + d.a*v (next x) +
      d.s*(v (next x)*v (next (next x)))) : ∀ x, v x = 1 := by
  obtain ⟨i,hi⟩ := Finite.exists_min v
  suffices h : 1 ≤ v i from fun x ↦ (hv x).2.antisymm (h.trans (hi x))
  rcases he i with hi₁ | h
  · exact hi₁.ge
  by_contra! small
  have hprod : 2*v i-1 ≤ v (next i)*v (next (next i)) := by
    nlinarith only [hi (next i),hi (next (next i)),mul_nonneg
      (sub_nonneg.mpr (hv (next i)).2) (sub_nonneg.mpr (hv (next (next i))).2)]
  nlinarith only [h,mul_le_mul_of_nonneg_left (hi (next i)) d.single_nonneg,
    mul_le_mul_of_nonneg_left hprod d.both_nonneg,
    mul_pos (sub_pos.mpr d.subcritical) (sub_pos.mpr small)]

private theorem honest : Cooperates d.programs := by
  have h := d.all_one (fun x ↦ (mass d.programs x true).toReal)
    (fun x ↦ ⟨ENNReal.toReal_nonneg,sub_nonneg.mp (missing_prob_mem d.programs x).1⟩)
    (fun x ↦ Or.inr (d.equations d.programs (x := x) rfl).1)
  exact fun x ↦ (ENNReal.toReal_eq_one_iff _).mp (h x)

private theorem terminates_defect (i : Fin 3) :
    Terminates (replace d.programs i (defect _ i)) := by
  let P := replace d.programs i (defect _ i)
  let v := fun x ↦ (mass P x false + mass P x true).toReal
  have expand (x) : v x = (mass P x false).toReal + (mass P x true).toReal :=
    ENNReal.toReal_add (mass_ne_top P x false) (mass_ne_top P x true)
  have h := d.all_one v (fun x ↦ ⟨ENNReal.toReal_nonneg,by
    simpa [v] using ENNReal.toReal_mono ENNReal.one_ne_top (mass_add_le_one P x)⟩) (by
    intro x
    by_cases hi : x = i
    · subst x
      exact Or.inl (by simp [v,P,mass_defect])
    · right
      have he := d.equations P (Function.update_of_ne hi ..)
      simp only [expand]
      linarith only [he.1,he.2])
  exact fun x ↦ (ENNReal.toReal_eq_one_iff _).mp (h x)

private theorem call_sum (x : Fin 3) :
    ∑ j, directCalls d.programs x j = ENNReal.ofReal d.p := by
  let P := d.programs
  let w : Fin 3 → ℝ≥0∞ := fun _ ↦ 1
  let count := fun k ↦ occupation P (directReward P x w) (.running x k [])
  have stepCount (k) := direct_occupation_step P x k w
  have noCalls (b : Bool) : count (terminal b) = 0 := by
    rw [show count (terminal b) = _ from stepCount _]
    cases b <;> simp [P,programs,terminal,avg_pure]
  have last (b : Bool) : count (if b then 3 else 4) = 1 := by
    have zero₂ : count 2 = 0 := noCalls false
    rw [show count (if b then 3 else 4) = _ from stepCount _]
    cases b <;> simp [P,programs,avg_pure,returned,← show ∀ k, count k =
      occupation P (directReward P x w) (.running x k []) from fun _ ↦ rfl,noCalls,zero₂,w]
  have c₁ : count 1 = 0 := noCalls true
  have c₂ : count 2 = 0 := noCalls false
  have c₃ : count 3 = 1 := last true
  have c₄ : count 4 = 1 := last false
  have ret : mass P (next x) false + mass P (next x) true = 1 :=
    d.honest.terminates (next x)
  have start : count 0 = ENNReal.ofReal d.p := by
    rw [show count 0 = _ from stepCount _]
    simp only [P,programs,avg_map,d.avg_draw,commands,returned,result_mass_enter,
      ← show ∀ k, count k = occupation P (directReward P x w) (.running x k []) from fun _ ↦ rfl,
      terminal,Bool.false_eq_true,↓reduceIte,c₁,c₂,c₃,c₄,mul_zero,mul_one,zero_add,add_zero,ret,w]
    simp [p,two_mul,mul_add,
      ENNReal.ofReal_add d.single_nonneg (add_nonneg d.both_nonneg d.both_nonneg),
      ENNReal.ofReal_add d.both_nonneg d.both_nonneg]
  have hw := occupation_weighted P x w
  simpa only [w,mul_one] using hw.symm.trans start

/-- Detection at root x when target i is replaced by constant defection. -/
noncomputable def detection (i x : Fin 3) : ℝ :=
  (mass (replace d.programs i (defect _ i)) x false).toReal

/-- The fully cooperating profile spends its whole expected budget. After any constant
defection all roots terminate, and the two other roots' detection probabilities sum to
p+a(a+s), an upper bound on the sustainable additive price. It is strictly less than p+p²
exactly when the two-call branch has positive mass. -/
theorem branching_detection :
    Cooperates d.programs ∧ ExpectedBudget d.programs d.p ∧
    (∀ x, ∑ j, directCalls d.programs x j = ENNReal.ofReal d.p) ∧
    ∀ i, Terminates (replace d.programs i (defect _ i)) ∧
      d.detection i (next (next i)) = d.a+d.s ∧ d.detection i (next i) = d.s+d.a*(d.a+d.s) ∧
      d.detection i (next (next i)) + d.detection i (next i) = d.p+d.a*(d.a+d.s) ∧
      (d.detection i (next (next i)) + d.detection i (next i) < d.p+d.p^2 ↔ 0 < d.s) ∧
      ∀ b c, 0 < b → Nash d.programs b c →
        c/b ≤ d.detection i (next (next i)) + d.detection i (next i) := by
  refine ⟨d.honest,fun x ↦ (d.call_sum x).le,d.call_sum,?_⟩
  intro i
  let D := replace d.programs i (defect _ i)
  let near := next (next i)
  let far := next i
  have around : next near = i := by fin_cases i <;> rfl
  have hn : near ≠ i := by fin_cases i <;> decide
  have hf : far ≠ i := by fin_cases i <;> decide
  have term := d.terminates_defect i
  have missing (x) : (mass D x false).toReal = 1-(mass D x true).toReal := by
    have he := congrArg ENNReal.toReal (term x)
    change (mass D x false + mass D x true).toReal = (1:ℝ≥0∞).toReal at he
    rw [ENNReal.toReal_add (mass_ne_top D x false) (mass_ne_top D x true),
      ENNReal.toReal_one] at he
    linarith
  have stop : (mass D i true).toReal = 0 := by simp [D,mass_defect]
  have close := (d.equations D (Function.update_of_ne hn ..)).1
  have other := (d.equations D (Function.update_of_ne hf ..)).1
  simp only [around,stop,mul_zero,zero_mul,add_zero] at close
  simp only [show next far = near from rfl,around,stop,mul_zero,add_zero,close] at other
  have v : (mass D near false).toReal = d.a+d.s := by rw [missing,close]; ring
  have u : (mass D far false).toReal = d.s+d.a*(d.a+d.s) := by rw [missing,other]; ring
  refine ⟨term,v,u,?_,?_,?_⟩
  · change (mass D near false).toReal + (mass D far false).toReal = _
    rw [v,u,p]
    ring
  · change (mass D near false).toReal + (mass D far false).toReal < _ ↔ _
    rw [v,u,p]
    constructor
    · intro h
      by_contra! h₀
      rw [h₀.antisymm d.both_nonneg] at h
      nlinarith only [h]
    · intro hs
      nlinarith only [mul_nonneg d.single_nonneg d.both_nonneg, sq_pos_of_pos hs]
  · intro b c hb hN
    have pair : univ.erase i = {near,far} := by fin_cases i <;> decide
    have distinct : near ∉ ({far} : Finset _) := by fin_cases i <;> decide
    have hpay : payoff D b c i ≤ payoff d.programs b c i := hN.2 i (defect _ i)
    simp only [payoff,pair,sum_insert distinct,sum_singleton,d.honest near,d.honest far,d.honest i,
      ENNReal.toReal_one,
      stop,mul_zero,sub_zero,mul_one] at hpay
    apply (div_le_iff₀ hb).mpr
    change c ≤ ((mass D near false).toReal + (mass D far false).toReal)*b
    rw [missing,missing]
    linarith only [hpay]

end Draw
end ProgramEquilibrium.BranchingTriangle
