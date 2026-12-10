module

public import ProgramEquilibrium.Recovery

/-! # Retrying a defecting reply passes the first-call tests and fails Nash -/

@[expose] public section
namespace ProgramEquilibrium.RetryExample
open Finset Recovery
open scoped ENNReal

def peer : Fin 2 → Fin 2 := ![1,0]

/-- After a D reply (state 2), call the same peer again and copy that reply. -/
noncomputable def recovery : OpenProfile 2 := fun x s ↦ match s with
  | 0 => PMF.pure (.call (peer x) trivial (fun b ↦ if b then 1 else 3))
  | _+1 => PMF.pure (.finish false)

noncomputable abbrev programs (p : ℝ) (hp : p ≤ 1) := profile peer p hp recovery

private theorem retry_value (P : OpenProfile 2) {p hp x} (hx : P x = programs p hp x) :
    value P x 2 = (mass P (peer x) true).toReal := by
  have h₁ : value P x 1 = 1 := (pure_value P (hx ▸ rfl : P x 1 = _)).trans (finish_value P x true)
  have h₃ : value P x 3 = 0 := (pure_value P (hx ▸ rfl : P x 3 = _)).trans (finish_value P x false)
  rw [pure_value P (cmd := .call (peer x) trivial (fun b ↦ if b then 1 else 3)) (congrFun hx 2),
    call_value]
  simp [h₁,h₃]

private theorem peer_ne (x : Fin 2) : x ≠ peer x := by fin_cases x <;> decide

private theorem retry_loss {p : ℝ} (hp : 0 < p) (hp' : p < 1) (x : Fin 2)
    {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    oracleLoss (programs p hp'.le) (peer x) x q hq.2 = p*q^2 := by
  let P := programs p hp'.le
  let B := replace P (peer x) (bernoulliDefect _ _ q hq.2)
  have hx : B x = P x := Function.update_of_ne (peer_ne x) ..
  have h := root_value B hx hp.le
  rw [retry_value B hx] at h
  have hm := mass_bernoulli_defect P (peer x) hq
  change ∀ a, (mass B (peer x) a).toReal = _ at hm
  simp only [hm,↓reduceIte,Bool.false_eq_true] at h
  change 1 - (mass B x true).toReal = _
  rw [h]; ring

private theorem first {p : ℝ} (hp : p ≤ 1) (x : Fin 2) (w : Fin 2 → (Bool → ℕ) → ℝ≥0∞) :
    firstCall (programs p hp) x w = ENNReal.ofReal p * w (peer x) (fun a ↦ if a then 1 else 2) := by
  have hs (t) : firstCallBy (programs p hp) x w (t+1) 0 =
      ENNReal.ofReal p * w (peer x) (fun a ↦ if a then 1 else 2) := by
    simp [firstCallBy,programs,profile,avg_mix]
  apply le_antisymm
  · apply iSup_le
    intro t
    cases t with
    | zero => exact zero_le
    | succ t => exact (hs t).le
  · exact (hs 0).ge.trans (le_iSup (fun t ↦ firstCallBy (programs p hp) x w t 0) 1)

/-- For every 0 < p < 1, the actual two-player retry programs meet the expected
budget, cooperate, and pass all five first-call observations at the common threshold.
An immediate fair defector violates both Nash conditions at c/b = p. -/
theorem retry_counterexample {p b : ℝ} (hp : 0 < p) (hp' : p < 1) (hb : 0 < b) :
    Cooperates (programs p hp'.le) ∧ ExpectedBudget (programs p hp'.le) p ∧
    (∀ x, singleCall (programs p hp'.le) x (peer x) = ENNReal.ofReal p ∧
      firstCall (programs p hp'.le) x (fun _ _ ↦ 1) = ENNReal.ofReal p ∧
      laterCalls (programs p hp'.le) x (fun _ ↦ 1) = 0 ∧ lossAfterC (programs p hp'.le) x = 0 ∧
      (mass (replace (programs p hp'.le) (peer x) (defect _ _)) x true).toReal = 1-p) ∧
    ¬ Nash (programs p hp'.le) b (b*p) ∧ ¬ UnanimityNash (programs p hp'.le) b (b*p) := by
  let P := programs p hp'.le
  have hc : Cooperates P := cooperates peer hp hp' recovery
  have hbud : ExpectedBudget P p := budget peer hp hp' recovery
  have hratio : b*p/b = p := by field_simp
  have half : (1/2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hloss : oracleLoss P 0 1 (1/2) half.2 = p*(1/2)^2 := retry_loss hp hp' 1 half
  have hset : (univ.erase (0 : Fin 2)) = {1} := by decide
  refine ⟨hc,hbud,fun x ↦ ?_,?_,?_⟩
  · have hf : firstCall P x (fun _ _ ↦ 1) = ENNReal.ofReal p := by simp [P,first]
    have hl : laterCalls P x (fun _ ↦ 1) = 0 := by
      have h := first_call_add_later_le P x (fun _ ↦ 1)
      simp only [hf,mul_one] at h
      apply le_antisymm _ zero_le
      apply (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
      simpa only [add_zero] using h.trans (hbud x)
    refine ⟨?_,hf,hl,loss_after_c_eq_zero _ hc x,?_⟩
    · rw [single_call_of_later_zero _ _ _ hl]
      simp [P,first]
    · let D := replace P (peer x) (defect _ _)
      have hx : D x = P x := Function.update_of_ne (peer_ne x) ..
      have h := root_value D hx hp.le
      rw [retry_value D hx] at h
      simpa [D,mass_defect] using h
  · intro hn
    have h := (nash_iff_bernoulli P hc hb).mp hn 0 (1/2) half
    rw [hset,sum_singleton,hloss,hratio] at h
    linarith
  · intro hn
    have h := (unanimity_nash_iff_bernoulli P hc hb).mp hn 0 (1/2) half
    rw [hset,prod_singleton,hloss,hratio] at h
    linarith

end ProgramEquilibrium.RetryExample
