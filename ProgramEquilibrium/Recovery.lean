module

public import ProgramEquilibrium.BernoulliTest
public import ProgramEquilibrium.AdaptiveBehavior

/-! # Evaluating the reply-dependent recovery examples in the adaptive interpreter -/

@[expose] public section
namespace ProgramEquilibrium.Recovery
open Finset
open scoped ENNReal

variable {n : ℕ}
abbrev OpenProfile (n : ℕ) := Profile (OpenCalls n)

noncomputable def mix {α : Type*} (p : ℝ) (hp : p ≤ 1) (yes no : α) : PMF α :=
  (PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal p else 1-ENNReal.ofReal p)
    (by simp [add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr hp)])).map
      (fun b ↦ if b then yes else no)

theorem avg_mix {α : Type*} (p hp) (yes no : α) (w : α → ℝ≥0∞) :
    avg (mix p hp yes no) w = ENNReal.ofReal p * w yes + (1-ENNReal.ofReal p)*w no := by
  rw [mix,avg_map]
  simp [avg,tsum_fintype]

/-- The honest entry either contributes or calls its successor. A C reply contributes
immediately (state 1). A D reply enters the recovery code (state 2). -/
noncomputable def profile (next : Fin n → Fin n) (p : ℝ) (hp : p ≤ 1)
    (recover : OpenProfile n) : OpenProfile n := fun x s ↦ match s with
  | 0 => mix p hp (.call (next x) trivial (fun a ↦ if a then 1 else 2)) (.finish true)
  | 1 => PMF.pure (.finish true)
  | k+2 => recover x k

noncomputable def value (P : OpenProfile n) (x : Fin n) (s : ℕ) :=
  (resultMass P (.running x s []) true).toReal

noncomputable def commandValue (P : OpenProfile n) {x : Fin n} (cmd : Instruction (OpenCalls n) x) :=
  (resultMass P (dispatch [] cmd) true).toReal

private theorem finite_result (P : OpenProfile n) (c : Config n) :
    resultMass P c true ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ ↦ PMF.coe_le_one _ _)

@[simp] theorem finish_value (P : OpenProfile n) (x : Fin n) (b : Bool) :
    commandValue P (x := x) (.finish b) = if b then 1 else 0 := by
  cases b <;> simp [commandValue,dispatch]

theorem call_value (P : OpenProfile n) (x j : Fin n) (k : Bool → ℕ) :
    commandValue P (x := x) (.call j trivial k) =
      (mass P j false).toReal * value P x (k false) + (mass P j true).toReal * value P x (k true) := by
  have h := result_mass_graft P [(x,k)] true (enter j [])
  change resultMass P (enter j [(x,k)]) true = _ at h
  change (resultMass P (enter j [(x,k)]) true).toReal = _
  rw [h]
  simp only [returned,result_mass_enter,resumeCallers,value]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (mass_ne_top P j false) (finite_result P _))
    (ENNReal.mul_ne_top (mass_ne_top P j true) (finite_result P _))]
  simp

theorem pure_value (P : OpenProfile n) {x s cmd} (h : P x s = PMF.pure cmd) :
    value P x s = commandValue P cmd := by
  simp only [value,commandValue,result_mass_step P (.running x s []),step,h,avg_map,avg_pure]

theorem mix_value (P : OpenProfile n) {x s yes no p hp} (h : P x s = mix p hp yes no) (hp₀ : 0 ≤ p) :
    value P x s = p*commandValue P yes + (1-p)*commandValue P no := by
  simp only [value,result_mass_step P (.running x s []),step,h,avg_map,avg_mix]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite_result P _))
    (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) (finite_result P _))]
  simp [commandValue,ENNReal.toReal_ofReal hp₀,
    ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hp) ENNReal.one_ne_top]

variable {next : Fin n → Fin n} {p : ℝ} {hp : p ≤ 1} {recover : OpenProfile n}

theorem root_value (P : OpenProfile n) {x : Fin n} (hx : P x = profile next p hp recover x)
    (hp₀ : 0 ≤ p) : (mass P x true).toReal =
    1-p + p*((mass P (next x) true).toReal + (mass P (next x) false).toReal * value P x 2) := by
  have h₁ : value P x 1 = 1 := (pure_value P (hx ▸ rfl : P x 1 = _)).trans (finish_value P x true)
  have h₀ : P x 0 = _ := congrFun hx 0
  change value P x 0 = _
  rw [mix_value P (hp := hp) h₀ hp₀,call_value,finish_value]
  simp only [Bool.false_eq_true,↓reduceIte,h₁,mul_one]
  ring

theorem cooperates (next : Fin n → Fin n) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (recover : OpenProfile n) : Cooperates (profile next p hp₁.le recover) := by
  let P := profile next p hp₁.le recover
  intro x
  have : Nonempty (Fin n) := ⟨x⟩
  let f := fun j ↦ (mass P j true).toReal
  obtain ⟨i,hi⟩ := Finite.exists_min f
  have he := root_value P (x := i) rfl hp₀.le
  change f i = 1-p + p*(f (next i) + _) at he
  have hlo : 1 ≤ f i := by
    by_contra! small
    have hpos := mul_pos (sub_pos.mpr hp₁) (sub_pos.mpr small)
    have hz : 0 ≤ p * ((mass P (next i) false).toReal * value P i 2) :=
      mul_nonneg hp₀.le (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    nlinarith only [he, hpos, mul_le_mul_of_nonneg_left (hi (next i)) hp₀.le,hz]
  apply (ENNReal.toReal_eq_one_iff _).mp
  exact (sub_nonneg.mp (missing_prob_mem P x).1).antisymm (hlo.trans (hi x))

theorem direct (next : Fin n → Fin n) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (recover : OpenProfile n) (x j : Fin n) :
    directCalls (profile next p hp₁.le recover) x j = if next x = j then ENNReal.ofReal p else 0 := by
  let P := profile next p hp₁.le recover
  have hc : Cooperates P := cooperates next hp₀ hp₁ recover
  have hd : mass P (next x) false = 0 := by
    have h := mass_add_le_one P (next x)
    apply le_antisymm _ zero_le
    apply (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp
    simpa only [hc _,zero_add] using h
  let w := fun k : Fin n ↦ if k = j then (1 : ℝ≥0∞) else 0
  have hstop := direct_occupation_step P x 1 w
  simp only [P,profile,avg_pure] at hstop
  change occupation P (directReward P x w) (.running x 0 []) = _
  rw [direct_occupation_step]
  change avg (mix p hp₁.le _ _) _ = _
  rw [avg_mix]
  simp [w,returned,result_mass_enter,hd,hstop,P]

theorem budget (next : Fin n → Fin n) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (recover : OpenProfile n) : ExpectedBudget (profile next p hp₁.le recover) p := by
  intro x
  simp [direct next hp₀ hp₁ recover]

end ProgramEquilibrium.Recovery
