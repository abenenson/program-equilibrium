module

public import ProgramEquilibrium.Rescue
public import ProgramEquilibrium.AdaptiveLoss

/-! # The fair replacement detects every possible recovery after defection -/

@[expose] public section
namespace ProgramEquilibrium
open Finset
open scoped ENNReal
variable {n : ℕ} {G : Network n}

private noncomputable def draw (q : ℝ) (hq : q ≤ 1) : PMF Bool :=
  let w := ENNReal.ofReal q
  PMF.ofFintype (fun a ↦ if a then 1-w else w) (by
    have : w ≤ 1 := ENNReal.ofReal_le_one.mpr hq
    simp [tsub_add_cancel_of_le this])

/-- On a sampled defection, enter a marked local state before returning D (or looping). -/
private noncomputable def probe (P : Profile G) (i : Fin n) (q : ℝ) (hq : q ≤ 1) (kill : Bool) :=
  replace P i fun s ↦ if s = 0 then (draw q hq).map fun a ↦ if a then .finish true else .advance 1
    else PMF.pure (if kill then .advance 1 else .finish false)

private def marked (i : Fin n) : Config n → Prop
  | .running x s _ => x = i ∧ s ≠ 0
  | .done _ => False

private theorem trapped (P : Profile G) (i : Fin n) {q : ℝ} (hq : q ≤ 1)
    (c : Config n) (h : marked i c) (a : Bool) : resultMass (probe P i q hq true) c a = 0 := by
  apply le_antisymm _ zero_le
  apply iSup_le
  intro t
  induction t generalizing c with
  | zero => cases c <;> simp_all [marked, PMF.pure_apply]
  | succ t ih =>
    cases c with
    | done => exact False.elim h
    | running x s st =>
      obtain ⟨rfl,hs⟩ := h
      simpa [at_time_first, step, probe, replace, hs, PMF.pure_map, PMF.pure_bind, dispatch]
        using ih (.running x 1 st) ⟨rfl,by decide⟩

private theorem same_off_mark (P : Profile G) (i : Fin n) {q : ℝ} (hq : q ≤ 1)
    (c : Config n) (h : ¬marked i c) :
    step (probe P i q hq true) c = step (probe P i q hq false) c := by
  cases c with
  | done => rfl
  | running x s st =>
    by_cases hx : x = i
    · subst x
      have hs : s = 0 := by simpa [marked] using h
      simp [step,probe,replace,hs]
    · simp [step,probe,replace,hx]

private theorem support_interior (P : Profile G) (i : Fin n) {q : ℝ} (hq : q ≤ 1) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) (c : Config n) :
    (step (probe P i q hq false) c).support ⊆
      (step (probe P i s hs.2.le false) c).support := by
  cases c with
  | done => rfl
  | running x s st =>
    by_cases hx : x = i
    · subst x
      by_cases hs : s = 0
      · subst s
        simp only [step, probe, replace, Function.update_self, ↓reduceIte, PMF.support_map]
        apply Set.image_mono
        apply Set.image_mono
        intro a _
        rw [PMF.mem_support_iff]
        cases a <;> simp [draw, ENNReal.ofReal_eq_zero, tsub_eq_zero_iff_le, ENNReal.one_le_ofReal, hs.1.not_ge, hs.2.not_ge]
      · simp [step,probe,replace,hs]
    · simp [step,probe,replace,hx]

private theorem probe_entry (P : Profile G) (i : Fin n) {q : ℝ} (hq : q ≤ 1)
    (kill a : Bool) (st : List (Frame n)) :
    let R := probe P i q hq kill
    resultMass R (enter i st) a =
      (1-ENNReal.ofReal q) * resultMass R (dispatch st (.finish true : Instruction G i)) a +
      ENNReal.ofReal q * (if kill then 0 else
        resultMass R (dispatch st (.finish false : Instruction G i)) a) := by
  let R := probe P i q hq kill
  have hmarked : resultMass R (.running i 1 st) a = if kill then 0 else
      resultMass R (dispatch st (.finish false : Instruction G i)) a := by
    cases kill
    · rw [result_mass_step]
      simp [R,step,probe,replace,PMF.pure_map]
    · exact trapped P i hq (.running i 1 st) ⟨rfl,by decide⟩ a
  dsimp only
  rw [result_mass_step]
  simp only [enter, step, probe, replace, Function.update_self, ↓reduceIte, avg_map]
  simp only [avg, tsum_fintype, Fintype.sum_bool, draw, PMF.ofFintype_apply, Bool.false_eq_true,
    ↓reduceIte]
  change _ + ENNReal.ofReal q * resultMass R (.running i 1 st) a = _
  rw [hmarked]
  rfl

private theorem probe_mass (P : Profile G) (i : Fin n) {q : ℝ} (hq : q ≤ 1) (kill a : Bool) :
    mass (probe P i q hq kill) i a = if a then 1-ENNReal.ofReal q else
      if kill then 0 else ENNReal.ofReal q := by
  rw [← result_mass_enter, probe_entry]
  cases a <;> cases kill <;> simp [dispatch]

private theorem probe_eq_bernoulli (P : Profile G) (i : Fin n) {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    (x : Fin n) (a : Bool) : mass (probe P i q hq.2 false) x a =
      mass (replace P i (bernoulliDefect G i q hq.2)) x a := by
  apply oracle_substitution _ _ i (fun y hy ↦ by simp [probe, replace, hy])
  intro z
  apply (ENNReal.toReal_eq_toReal_iff' (mass_ne_top _ _ _) (mass_ne_top _ _ _)).mp
  rw [probe_mass, mass_bernoulli_defect _ _ hq]
  cases z <;> simp [ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hq.2) ENNReal.one_ne_top,
    ENNReal.toReal_ofReal hq.1]

private theorem probe_kill_loss (P : Profile G) (i : Fin n) {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    (x : Fin n) : q * (rootEntry P x i).toReal ≤ missingProb (probe P i q hq.2 true) x := by
  let R := probe P i q hq.2 true
  let w := ENNReal.ofReal q
  have h (c : Config n) (t : ℕ) : w * entryBy P i t c + resultMass R c true ≤ 1 := by
    induction t generalizing c with
    | zero => simpa only [entryBy, mul_zero, zero_add, resultMass] using (iSup_le fun t ↦ PMF.coe_le_one (atTime R c t) (.done true))
    | succ t ih =>
      cases c with
      | done b => cases b <;> simp [entryBy,entryStep]
      | running z s st =>
        by_cases hz : z = i
        · subst z
          simp only [entryBy,entryStep,↓reduceIte,mul_one]
          by_cases hs : s = 0
          · subst s
            change w + resultMass R (enter i st) true ≤ 1
            rw [show resultMass R (enter i st) true = _ from probe_entry ..]
            simp only [↓reduceIte,mul_zero,add_zero]
            have hv : resultMass R (dispatch st (.finish true : Instruction G i)) true ≤ 1 :=
              iSup_le fun _ ↦ PMF.coe_le_one ..
            calc _ ≤ w + (1-w) := add_le_add_right (mul_le_of_le_one_right zero_le hv) _
                 _ = 1 := add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr hq.2)
          · rw [show resultMass R (.running i s st) true = 0 from trapped P i hq.2 (.running i s st) ⟨rfl,hs⟩ true, add_zero]
            exact ENNReal.ofReal_le_one.mpr hq.2
        · simp only [entryBy,entryStep,ite_eq_right hz]
          rw [result_mass_step]
          have hsame : step R (.running z s st) = step P (.running z s st) := by simp [step,R,probe,replace,hz]
          rw [hsame, mul_comm w, ← avg_mul_const, ← avg_add]
          exact (avg_mono _ (fun c ↦ by simpa [mul_comm w] using ih c)).trans (avg_const _ 1).le
  have hsup : w * rootEntry P x i + mass R x true ≤ 1 := by
    rw [rootEntry, entryProb, ENNReal.mul_iSup, ENNReal.iSup_add]
    exact iSup_le (h (enter x []))
  have hfin := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top ENNReal.one_ne_top hsup)
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top hsup
  rw [ENNReal.toReal_add hfin.1 hfin.2, ENNReal.toReal_mul, ENNReal.toReal_one] at hr
  simpa [w, ENNReal.toReal_ofReal hq.1, missingProb, R, le_sub_iff_add_le] using hr

/-- At an interior test rate both marked outcomes have positive support. -/
private theorem interior_transfer (P : Profile G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget P p) (hc : Cooperates P) (i x : Fin n)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hfair : oracleLoss P i x s hs.2.le =
      s * (expectedRouting P hp hp' h).firstHit x i) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    q * (rootEntry P x i).toReal ≤ oracleLoss P i x q hq.2 := by
  let hf : s ∈ Set.Icc 0 1 := ⟨hs.1.le,hs.2.le⟩
  let F := probe P i s hf.2 false
  let K := probe P i s hf.2 true
  let S := probe P i q hq.2 false
  let Z := probe P i q hq.2 true
  have hK : missingProb K x ≤ missingProb K i * (expectedRouting P hp hp' h).firstHit x i :=
    adaptive_loss_le_scaled_hit P i _ hp hp' h hc x
  have heK : missingProb K i = s := by
    simp [K, missingProb, probe_mass, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hf.2) ENNReal.one_ne_top, ENNReal.toReal_ofReal hf.1]
  rw [heK, ← hfair] at hK
  have heF : missingProb F x = oracleLoss P i x s hf.2 := by
    unfold missingProb oracleLoss
    rw [show mass F x true = _ from probe_eq_bernoulli P i hf x true]
    rfl
  have hKF := kill_le F K (marked i) (fun c hh ↦ trapped P i hf.2 c hh true)
    (same_off_mark P i hf.2) (enter x [])
  have hFK : mass F x true ≤ mass K x true := by
    apply (ENNReal.toReal_le_toReal (mass_ne_top F x true) (mass_ne_top K x true)).mp
    rw [← heF] at hK
    unfold missingProb at hK
    linarith
  have hclean := no_rescue_of_support F K S Z (marked i) (fun c hh ↦ trapped P i hf.2 c hh true)
    (same_off_mark P i hf.2) (same_off_mark P i hq.2) (support_interior P i hq.2 hs)
    (enter x []) (hFK.antisymm hKF)
  apply (probe_kill_loss P i hq x).trans
  change 1-(mass Z x true).toReal ≤ 1-(mass (replace P i _) x true).toReal
  rw [← probe_eq_bernoulli P i hq x true]
  exact sub_le_sub_left (ENNReal.toReal_mono (mass_ne_top Z x true) hclean) 1

/-- At a root attaining its scaled first-hit upper bound against the fair coin, a missing
contribution at the first target visit cannot be rescued under any Bernoulli replacement. -/
theorem fair_test_transfer (P : Profile G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget P p) (hc : Cooperates P) (i x : Fin n)
    (hfair : oracleLoss P i x (1/2) (by norm_num) =
      (1/2) * (expectedRouting P hp hp' h).firstHit x i) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    q * (rootEntry P x i).toReal ≤ oracleLoss P i x q hq.2 :=
  interior_transfer P hp hp' h hc i x (s := 1/2) ⟨by norm_num,by norm_num⟩ hfair hq

private theorem killed_step (P : Profile G) (i : Fin n) {q : ℝ} (hq : q ≤ 1)
    (st : List (Frame n)) (t : ℕ) :
    let R := probe P i q hq true
    atTime R (enter i st) (t+1) (.done true) =
      (1-ENNReal.ofReal q) * atTime R (dispatch st (.finish true : Instruction G i)) t (.done true) := by
  let R := probe P i q hq true
  have hz : atTime R (.running i 1 st) t (.done true) = 0 :=
    nonpos_iff_eq_zero.mp ((le_iSup (fun k ↦ atTime R (.running i 1 st) k (.done true)) t).trans_eq
      (trapped P i hq (.running i 1 st) ⟨rfl,by decide⟩ true))
  dsimp only
  rw [at_time_first, PMF.bind_apply]
  change avg _ _ = _
  simp only [enter, step, probe, replace, Function.update_self, ↓reduceIte, avg_map]
  simp only [avg, tsum_fintype, Fintype.sum_bool, draw, PMF.ofFintype_apply, Bool.false_eq_true,
    ↓reduceIte]
  change _ + ENNReal.ofReal q * atTime R (.running i 1 st) t (.done true) = _
  rw [hz, mul_zero, add_zero]

/-- A monomial comparison lifts to killed transcripts: passing a target invocation
multiplies each contributing transcript by its corresponding survival factor. -/
private theorem killed_comparison (P : Profile G) (i : Fin n) {u v w : ℝ}
    (hu : u ≤ 1) (hv : v ≤ 1) (hw : w ≤ 1) (a b d K : ℝ≥0∞)
    (hh : ∀ k : ℕ, a*(1-ENNReal.ofReal u)^k + b*(1-ENNReal.ofReal v)^k ≤
      K + d*(1-ENNReal.ofReal w)^k) (c : Config n) :
    resultMass (probe P i u hu true) c true * a + resultMass (probe P i v hv true) c true * b ≤
      K + resultMass (probe P i w hw true) c true * d := by
  let U := probe P i u hu true
  let V := probe P i v hv true
  let W := probe P i w hw true
  have ht (t : ℕ) (c : Config n) (k : ℕ) :
      atTime U c t (.done true) * (a*(1-ENNReal.ofReal u)^k) +
      atTime V c t (.done true) * (b*(1-ENNReal.ofReal v)^k) ≤
        K + resultMass W c true * (d*(1-ENNReal.ofReal w)^k) := by
    induction t generalizing c k with
    | zero =>
      cases c with
      | done z => cases z <;> simp [PMF.pure_apply, hh]
      | running => simp [PMF.pure_apply]
    | succ t ih =>
      cases c with
      | done z => cases z <;> simp [PMF.pure_apply, hh]
      | running x s st =>
        by_cases hx : x = i
        · subst x
          by_cases hs : s = 0
          · subst s
            change atTime U (enter i st) _ _ * _ + atTime V (enter i st) _ _ * _ ≤
              K + resultMass W (enter i st) true * _
            rw [show atTime U (enter i st) _ _ = _ from killed_step ..,
              show atTime V (enter i st) _ _ = _ from killed_step ..,
              show resultMass W (enter i st) _ = _ from probe_entry ..]
            simpa only [↓reduceIte, mul_zero, add_zero, pow_succ, mul_assoc, mul_left_comm,
              mul_comm] using ih (dispatch st (.finish true : Instruction G i)) (k+1)
          · have hz (q : ℝ) (hq : q ≤ 1) : atTime (probe P i q hq true) (.running i s st)
                  (t+1) (.done true) = 0 :=
              nonpos_iff_eq_zero.mp ((le_iSup _ (t+1)).trans_eq
                (trapped P i hq (.running i s st) ⟨rfl,hs⟩ true))
            simp [U, V, hz]
        · let z := Config.running x s st
          have he (q : ℝ) (hq : q ≤ 1) : step (probe P i q hq true) z = step P z := by
            simp [z, step, probe, replace, hx]
          change atTime U z _ _ * _ + atTime V z _ _ * _ ≤ K + resultMass W z _ * _
          rw [at_time_first, at_time_first, PMF.bind_apply, PMF.bind_apply, result_mass_step]
          change avg (step U z) _ * _ + avg (step V z) _ * _ ≤ K + avg (step W z) _ * _
          rw [he u hu, he v hv, he w hw, ← avg_mul_const, ← avg_mul_const, ← avg_add,
            ← avg_mul_const, ← avg_const (step P z) K, ← avg_add]
          exact avg_mono _ (fun z' ↦ ih z' k)
  change resultMass U c true * a + resultMass V c true * b ≤ _
  simp only [resultMass, ENNReal.iSup_mul]
  rw [ENNReal.iSup_add_iSup_of_monotone]
  · exact iSup_le fun t ↦ by simpa [W, resultMass, ENNReal.iSup_mul] using ht t c 0
  all_goals exact fun _ _ h ↦ mul_le_mul_left (at_time_mono _ _ c h) _

private theorem survival_comparison (t : ℝ) (ht : t ∈ Set.Ioo 0 1) (k : ℕ) :
    (t+t^2)*t^k + ((1-t)*(1-t^2))*(0:ℝ)^k ≤ t^3 + (t^2)^k := by
  rcases k with _|k
  · simp; ring_nf; rfl
  · simp only [zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero]
    rw [pow_right_comm]
    cases k with
    | zero => simp; nlinarith
    | succ k =>
      have h₂ := pow_le_pow_of_le_one ht.1.le ht.2.le (by omega : 2 ≤ k+2)
      have h₁ := pow_le_pow_of_le_one ht.1.le ht.2.le (by omega : 1 ≤ k+2)
      rw [pow_one] at h₁
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₁)]

/-- Saturating the scaled first-hit bound at any one interior rate forces the
same peer to saturate it at every rate. -/
theorem interior_loss_transfer (P : Profile G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget P p) (hc : Cooperates P) (i x : Fin n)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hsat : oracleLoss P i x s hs.2.le = s * (expectedRouting P hp hp' h).firstHit x i)
    {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    oracleLoss P i x q hq.2 = q * (expectedRouting P hp hp' h).firstHit x i := by
  let H := (expectedRouting P hp hp' h).firstHit x i
  let t := Real.sqrt (1-s)
  have ht2 : t^2 = 1-s := Real.sq_sqrt (by linarith [hs.2])
  have ht : t ∈ Set.Ioo 0 1 := ⟨Real.sqrt_pos.2 (by linarith [hs.2]), by nlinarith [hs.1]⟩
  have hu : 1-t ∈ Set.Icc 0 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  let M (v : ℝ) (hv : v ≤ 1) := (mass (probe P i v hv true) x true).toReal
  have own {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
      missingProb (probe P i v hv.2 true) i = v := by
    simp [missingProb, probe_mass, ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hv.2)
      ENNReal.one_ne_top, ENNReal.toReal_ofReal hv.1]
  have hlo : 1 - (1-t)*H ≤ M (1-t) hu.2 := by
    have bound : missingProb (probe P i (1-t) hu.2 true) x ≤ (1-t)*H := by
      exact (adaptive_loss_le_scaled_hit P i _ hp hp' h hc x).trans_eq (congrArg (· * H) (own hu))
    dsimp only [M,H]; unfold missingProb at bound; linarith
  have hup : M s hs.2.le ≤ 1-s*H := by
    have hk := kill_le (probe P i s hs.2.le false) (probe P i s hs.2.le true) (marked i)
      (fun c hh ↦ trapped P i hs.2.le c hh true) (same_off_mark P i hs.2.le) (enter x [])
    have hb := probe_eq_bernoulli P i (show s ∈ Set.Icc 0 1 from ⟨hs.1.le,hs.2.le⟩) x true
    change mass _ x true ≤ mass _ x true at hk
    rw [hb] at hk
    have hh := ENNReal.toReal_mono (mass_ne_top _ _ _) hk
    unfold oracleLoss missingProb at hsat
    dsimp [M,H]; linarith
  have ha : 0 ≤ t+t^2 := by nlinarith [ht.1]
  have hb : 0 < (1-t)*(1-t^2) := mul_pos (by linarith [ht.2]) (by linarith [hs.1])
  have hk (k : ℕ) := ENNReal.ofReal_le_ofReal (survival_comparison t ht k)
  have hm := killed_comparison P i hu.2 (by norm_num : (1:ℝ) ≤ 1) hs.2.le
    (ENNReal.ofReal (t+t^2)) (ENNReal.ofReal ((1-t)*(1-t^2))) 1 (ENNReal.ofReal (t^3)) (by
      intro k
      have h₁ : 1-ENNReal.ofReal (1-t) = ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hu.1]; congr 1; ring
      have h₂ : 1-ENNReal.ofReal s = ENNReal.ofReal (t^2) := by
        rw [ht2, ENNReal.ofReal_sub _ hs.1.le, ENNReal.ofReal_one]
      rw [h₁,h₂]
      have ht0 : 0 ≤ t := ht.1.le
      have h := hk k
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb.le] at h
      simpa [ENNReal.ofReal_pow ht0, ENNReal.ofReal_pow (sq_nonneg t), ENNReal.ofReal_pow (le_refl (0:ℝ))] using h) (enter x [])
  simp only [result_mass_enter, mul_one] at hm
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,mass_ne_top _ _ _⟩) hm
  simp only [ENNReal.toReal_add (ENNReal.mul_ne_top (mass_ne_top _ _ _) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top (mass_ne_top _ _ _) ENNReal.ofReal_ne_top),
    ENNReal.toReal_add ENNReal.ofReal_ne_top (mass_ne_top _ _ _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb.le, ENNReal.toReal_ofReal (pow_nonneg ht.1.le 3)] at hr
  change M (1-t) _ * _ + M 1 _ * _ ≤ t^3 + M s _ at hr
  have hD : M 1 (by norm_num) ≤ 1-H := by
    apply le_of_mul_le_mul_right _ hb
    nlinarith only [hr,hup,mul_le_mul_of_nonneg_right hlo ha,
      show s*H=(1-t^2)*H by rw [ht2]; ring]
  have he := result_mass_le_replace_add_entry P i
    (fun z ↦ if z=0 then (draw 1 (by norm_num)).map fun a ↦ if a then .finish true else .advance 1
      else PMF.pure (.advance 1)) (enter x []) true
  change resultMass P _ true ≤ resultMass (probe P i 1 (by norm_num) true) _ true + _ at he
  rw [result_mass_enter, hc x, result_mass_enter] at he
  have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨mass_ne_top _ _ _,
    ne_top_of_le_ne_top ENNReal.one_ne_top (entry_prob_le_one P i _)⟩) he
  rw [ENNReal.toReal_add (mass_ne_top _ _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top
    (entry_prob_le_one P i _)), ENNReal.toReal_one] at hh
  change 1 ≤ M 1 _ + (rootEntry P x i).toReal at hh
  have heq : H = (rootEntry P x i).toReal := le_antisymm (by linarith) (entry_le_first_hit P hp hp' h x i)
  apply le_antisymm
  · have hh := adaptive_loss_le_scaled_hit P i (bernoulliDefect G i q hq.2) hp hp' h hc x
    simpa [oracleLoss,missingProb,mass_bernoulli_defect P i hq] using hh
  · change q*H ≤ _; rw [heq]; exact interior_transfer P hp hp' h hc i x hs hsat hq

/-- Meeting the scaled-hit ceiling at the fair rate forces equality of the actual
entry probability and the matrix first hit, even on a single peer of a slack column. -/
theorem entry_eq_hit_of_fair_loss (P : Profile G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget P p) (hc : Cooperates P) (i x : Fin n)
    (hfair : oracleLoss P i x (1/2) (by norm_num) =
      (1/2) * (expectedRouting P hp hp' h).firstHit x i) :
    (rootEntry P x i).toReal = (expectedRouting P hp hp' h).firstHit x i := by
  let d := bernoulliDefect G i 1 (by norm_num)
  have hq := interior_loss_transfer P hp hp' h hc i x (s := 1/2) ⟨by norm_num,by norm_num⟩
    hfair (q := 1) ⟨zero_le_one,le_rfl⟩
  have he := result_mass_le_replace_add_entry P i d (enter x []) true
  rw [result_mass_enter, hc x, result_mass_enter] at he
  have hfin := ne_top_of_le_ne_top ENNReal.one_ne_top (entry_prob_le_one P i (enter x []))
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨mass_ne_top _ _ _, hfin⟩) he
  rw [ENNReal.toReal_add (mass_ne_top _ _ _) hfin, ENNReal.toReal_one] at hr
  change 1 ≤ (mass (replace P i d) x true).toReal + (rootEntry P x i).toReal at hr
  change 1-(mass (replace P i d) x true).toReal = 1*_ at hq
  exact (entry_le_first_hit P hp hp' h x i).antisymm (by linarith)

end ProgramEquilibrium
