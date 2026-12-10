module

public import ProgramEquilibrium.Recovery

/-! # An adaptive triangle at the two universal prices -/

@[expose] public section
namespace ProgramEquilibrium.TriangleRecovery
open Finset Recovery
open scoped ENNReal

def next : Fin 3 → Fin 3 := ![1,2,0]

private theorem cycle (i) : next (next (next i)) = i := by fin_cases i <;> rfl
private theorem far_ne (i) : next i ≠ i := by fin_cases i <;> decide
private theorem near_ne (i) : next (next i) ≠ i := by fin_cases i <;> decide
private theorem peers (i) : univ.erase i = {next i, next (next i)} := by fin_cases i <;> decide

/-- On D, toss a 1/10 coin. On a successful draw call *both* peers. States 3 and 4
remember the first reply while the second call runs; state 5 returns D. -/
noncomputable def recovery : OpenProfile 3 := fun x s ↦ match s with
  | 0 => mix (1/10) (by norm_num) (.call (next x) trivial (fun a ↦ if a then 3 else 4)) (.finish false)
  | 1 => PMF.pure (.call (next (next x)) trivial (fun a ↦ if a then 1 else 5))
  | 2 => PMF.pure (.call (next (next x)) trivial (fun _ ↦ 5))
  | _+3 => PMF.pure (.finish false)

noncomputable abbrev programs := profile next (1/2) (by norm_num) recovery

private theorem rescue (P : OpenProfile 3) {x} (hx : P x = programs x) :
    value P x 2 = (1/10)*(mass P (next x) true).toReal*(mass P (next (next x)) true).toReal := by
  have h₁ : value P x 1 = 1 := (pure_value P (hx ▸ rfl : P x 1 = _)).trans (finish_value P x true)
  have h₅ : value P x 5 = 0 := (pure_value P (hx ▸ rfl : P x 5 = _)).trans (finish_value P x false)
  have h₃ : value P x 3 = (mass P (next (next x)) true).toReal := by
    rw [pure_value P (cmd := .call (next (next x)) trivial (fun a ↦ if a then 1 else 5)) (congrFun hx 3),
      call_value]
    simp [h₁,h₅]
  have h₄ : value P x 4 = 0 := by
    rw [pure_value P (cmd := .call (next (next x)) trivial (fun _ ↦ 5)) (congrFun hx 4),call_value]
    simp [h₅]
  rw [mix_value P (p := 1/10) (hp := by norm_num) (congrFun hx 2) (by norm_num),
    call_value,finish_value]
  simp [h₃,h₄,mul_assoc]

/-- Polynomial bounds on the near (v) and far (u) losses. The near player's D mass d
can be smaller than its missing-contribution probability v. -/
private theorem column_bounds {q u v d : ℝ} (hq : q ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) (hd : 0 ≤ d) (hdv : d ≤ v)
    (heV : v = q/2 - q*(1-q)*(1-u)/20)
    (heU : u = v/2 - d*(1-v)*(1-q)/20) :
    (5/8)*q ≤ u+v-u*v ∧ (q = 1/2 → u+v < (3/4)*q) := by
  have hq' := sub_nonneg.mpr hq.2
  have hqq := mul_nonneg hq.1 hq'
  have vmax : v ≤ q/2 := by linarith [mul_nonneg hqq (sub_nonneg.mpr hu.2)]
  have dv : 0 ≤ d*(1-v) := mul_nonneg hd (sub_nonneg.mpr hv.2)
  have umax : u ≤ v/2 := by linarith [mul_nonneg dv hq']
  have hmul : d*(1-v) ≤ q/2 :=
    ((mul_le_of_le_one_right hd (by linarith [hv.1])).trans hdv).trans vmax
  have prodmax := mul_le_mul (by linarith : u ≤ q/4) vmax hv.1 (by linarith [hq.1])
  constructor
  · nlinarith only [heU,heV,prodmax,mul_le_mul_of_nonneg_right hmul hq',
      mul_le_of_le_one_right hqq (by linarith [hu.1] : 1-u ≤ 1),hqq]
  · rintro rfl
    nlinarith only [heV,umax,vmax]

private theorem tests (i : Fin 3) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    let u := oracleLoss programs i (next i) q hq.2
    let v := oracleLoss programs i (next (next i)) q hq.2
    (5/8)*q ≤ u+v-u*v ∧ (q = 1/2 → u+v < (3/4)*q) := by
  let B := replace programs i (bernoulliDefect _ i q hq.2)
  let a := next (next i)
  let z := next i
  have ha : B a = programs a := Function.update_of_ne (near_ne i) ..
  have hz : B z = programs z := Function.update_of_ne (far_ne i) ..
  have hA := root_value B ha (by norm_num)
  have hZ := root_value B hz (by norm_num)
  rw [rescue B ha] at hA
  rw [rescue B hz] at hZ
  have hi := mass_bernoulli_defect programs i hq
  change ∀ b, (mass B i b).toReal = _ at hi
  have na : next a = i := cycle i
  have nz : next z = a := rfl
  simp only [na,nz,hi,↓reduceIte,Bool.false_eq_true] at hA hZ
  apply column_bounds (d := (mass B a false).toReal) hq (missing_prob_mem B z) (missing_prob_mem B a)
    ENNReal.toReal_nonneg
  · have h := ENNReal.toReal_mono ENNReal.one_ne_top (mass_add_le_one B a)
    rw [ENNReal.toReal_add (mass_ne_top B a false) (mass_ne_top B a true),ENNReal.toReal_one] at h
    change _ ≤ 1-(mass B a true).toReal
    linarith
  · change 1-(mass B a true).toReal = q/2 - q*(1-q)*(1-(1-(mass B z true).toReal))/20
    change (mass B a true).toReal = 1-1/2 + 1/2*((1-q) + q*(1/10*(1-q)*(mass B z true).toReal)) at hA
    linarith only [hA]
  · change 1-(mass B z true).toReal = (1-(mass B a true).toReal)/2 -
      (mass B a false).toReal*(1-(1-(mass B a true).toReal))*(1-q)/20
    linarith only [hZ]

/-- With p=1/2 the recovery triangle is fully cooperating within its adaptive budget.
It sustains both games at 5/8, but fails the additive test at the additive threshold 3/4. -/
theorem triangle_separation (b : ℝ) (hb : 0 < b) :
    ExpectedBudget programs (1/2) ∧ Cooperates programs ∧
    UnanimityNash programs b (b*(5/8)) ∧ Nash programs b (b*(5/8)) ∧
    ¬ Nash programs b (b*(3/4)) := by
  have hc : Cooperates programs := cooperates next (by norm_num) (by norm_num) recovery
  refine ⟨budget next (by norm_num) (by norm_num) recovery,hc,?_,?_,?_⟩
  · apply (unanimity_nash_iff_bernoulli programs hc hb).mpr
    intro i q hq
    rw [peers,prod_insert (by simpa using (far_ne (next i)).symm),prod_singleton,
      mul_div_cancel_left₀ _ hb.ne']
    linarith only [(tests i q hq).1]
  · apply (nash_iff_bernoulli programs hc hb).mpr
    intro i q hq
    rw [peers,sum_insert (by simpa using (far_ne (next i)).symm),sum_singleton,
      mul_div_cancel_left₀ _ hb.ne']
    linarith only [(tests i q hq).1,
      mul_nonneg (show 0 ≤ oracleLoss programs i (next i) q hq.2 from (missing_prob_mem _ _).1)
        (show 0 ≤ oracleLoss programs i (next (next i)) q hq.2 from (missing_prob_mem _ _).1)]
  · intro h
    have half : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
    have hh := (nash_iff_bernoulli programs hc hb).mp h 0 (1/2) half
    rw [peers,sum_insert (by decide),sum_singleton,mul_div_cancel_left₀ _ hb.ne'] at hh
    exact ((tests 0 _ half).2 rfl).not_ge hh

end ProgramEquilibrium.TriangleRecovery
