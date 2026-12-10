module

public import ProgramEquilibrium.FairTest
public import ProgramEquilibrium.AdaptiveBehavior

/-! # Adaptive additive equilibria at the universal threshold

`adaptive_fair_coin_iff` characterizes the routing, entry probabilities and fair-coin losses.
`adaptive_interior_test_iff` uses one interior rate per player. The fair-coin specialization
is `adaptive_single_test_iff`. On a binding graph-specific column, use `binding_interior_loss`
or its specialization `binding_fair_loss`.
-/

@[expose] public section
namespace ProgramEquilibrium
open Finset
variable {n : ℕ} {G : Network n} {p b c : ℝ}

/-- At the additive threshold a single fair replacement per target completes the
characterization. Each other root must lose exactly half its cycle hit under this test. -/
theorem adaptive_fair_coin_iff (P : Profile G) (hn : 2 ≤ n) (hp : 0 < p)
    (hp' : p < 1) (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hb : 0 < b) (hT : c/b = threshold n p) :
    Nash (openProfile P) b c ↔
      (∃ σ, SpanningCycle G σ ∧ (expectedRouting (openProfile P) hp hp' h).OnCycle σ) ∧
      (∀ x i, (rootEntry (openProfile P) x i).toReal =
        (expectedRouting (openProfile P) hp hp' h).firstHit x i) ∧
      ∀ i x, x ≠ i → oracleLoss (openProfile P) i x (1/2) (by norm_num) =
        (1/2) * (expectedRouting (openProfile P) hp hp' h).firstHit x i := by
  let M := openProfile P
  let A := expectedRouting M hp hp' h
  have hcol {σ} (hσ : A.OnCycle σ) i : A.exposure i = c/b := by
    simpa [hT] using A.exposure_of_on_cycle hσ i
  constructor
  · intro hN
    obtain ⟨⟨σ,hG,hσ⟩,he⟩ := adaptive_additive_rigidity P hn hp hp' h hc hN hb hT
    refine ⟨⟨σ,hG,hσ⟩,fun x i ↦ (he x i).2,?_⟩
    intro i x hx
    have hf : (1/2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num,by norm_num⟩
    have hub (y) : oracleLoss M i y (1/2) hf.2 ≤ (1/2) * A.firstHit y i := by
      have hh := adaptive_loss_le_scaled_hit M i (bernoulliDefect _ i _ hf.2) hp hp' h hc y
      simpa [oracleLoss, missingProb, mass_bernoulli_defect M i hf true] using hh
    have hlo := (nash_iff_bernoulli M hc hb).mp hN i _ hf
    apply (sum_eq_sum_iff_of_le (fun y (_ : y ∈ univ.erase i) ↦ hub y)).mp _ x (mem_erase.mpr ⟨hx,mem_univ _⟩)
    apply (sum_le_sum fun y _ ↦ hub y).antisymm
    rw [← mul_sum]
    change (1/2) * A.exposure i ≤ _
    rw [hcol hσ i, mul_comm]
    exact hlo
  · rintro ⟨⟨σ,_,hσ⟩,he,hfair⟩
    apply (nash_iff_bernoulli M hc hb).mpr
    intro i q hq
    rw [← hcol hσ i, mul_comm, Routing.exposure, mul_sum]
    apply sum_le_sum
    intro x hx
    have ht := fair_test_transfer M hp hp' h hc i x (hfair i x (ne_of_mem_erase hx)) hq
    rwa [he x i] at ht

/-- At the universal additive price two observable payoff comparisons per player
suffice, including for adaptive programs with off-path callbacks and divergence. -/
theorem adaptive_two_tests_iff (P : Profile G) (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hb : 0 < b) (hT : c/b = threshold n p) :
    Nash (openProfile P) b c ↔ ∀ i, gain (openProfile P) b c i (defect _ i) ≤ 0 ∧
      gain (openProfile P) b c i (bernoulliDefect _ i (1/2) (by norm_num)) ≤ 0 := by
  let M := openProfile P
  let A := expectedRouting M hp hp' h
  refine ⟨fun hN i ↦ ⟨sub_nonpos.mpr (hN.2 i _),sub_nonpos.mpr (hN.2 i _)⟩,fun ht ↦ ?_⟩
  have hd (i) : c/b ≤ ∑ x ∈ univ.erase i, defectLoss M x i := by
    have hi := (ht i).1
    rw [gain_defect_eq_loss _ hc] at hi
    exact (div_le_iff₀ hb).mpr (by linarith)
  have hub (x i) := (defect_loss_le_entry M hc x i).trans (entry_le_first_hit M hp hp' h x i)
  obtain ⟨σ,hσ⟩ := (A.additive_critical_iff (by simpa using hn)).mp fun i ↦ by
    rw [Fintype.card_fin, ← hT]
    exact (hd i).trans (sum_le_sum fun x _ ↦ hub x i)
  have he (i) : A.exposure i = c/b := by simpa [hT] using A.exposure_of_on_cycle hσ i
  obtain ⟨hcy,hsat⟩ := saturation_of_loss P hp hp' h hc σ hσ (fun x i hx ↦
    (sum_eq_sum_iff_of_le (fun y (_ : y ∈ univ.erase i) ↦ hub y i)).mp
      ((sum_le_sum fun y _ ↦ hub y i).antisymm ((he i).trans_le (hd i))) x
      (mem_erase.mpr ⟨hx,mem_univ x⟩))
  apply (adaptive_fair_coin_iff P hn hp hp' h hc hb hT).mpr
  refine ⟨hcy,fun x i ↦ (hsat x i).2,fun i x hx ↦ ?_⟩
  have hf : (1/2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num,by norm_num⟩
  have hi := (bernoulli_payoff_le_iff M hc hb i _ hf).mp (sub_nonpos.mp (ht i).2)
  have bound (y) : oracleLoss M i y (1/2) hf.2 ≤ (1/2) * A.firstHit y i := by
    simpa [oracleLoss,missingProb,mass_bernoulli_defect M i hf true] using
      adaptive_loss_le_scaled_hit M i (bernoulliDefect _ i _ hf.2) hp hp' h hc y
  apply (sum_eq_sum_iff_of_le (fun y (_ : y ∈ univ.erase i) ↦ bound y)).mp _ x
    (mem_erase.mpr ⟨hx,mem_univ x⟩)
  apply (sum_le_sum fun y _ ↦ bound y).antisymm
  rw [← mul_sum]
  change (1/2) * A.exposure i ≤ _
  rwa [he i,mul_comm]

/-- The fair-coin characterization together with its automatic first-call consequence. -/
theorem adaptive_additive_at_threshold_iff (P : Profile G) (hn : 2 ≤ n) (hp : 0 < p)
    (hp' : p < 1) (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hb : 0 < b) (hT : c/b = threshold n p) :
    Nash (openProfile P) b c ↔
      (∃ σ, SpanningCycle G σ ∧ (expectedRouting (openProfile P) hp hp' h).OnCycle σ) ∧
      (∀ x i, (rootEntry (openProfile P) x i).toReal =
        (expectedRouting (openProfile P) hp hp' h).firstHit x i) ∧
      (∀ x, laterCalls (openProfile P) x (fun _ ↦ 1) = 0) ∧
      ∀ i x, x ≠ i → oracleLoss (openProfile P) i x (1/2) (by norm_num) =
        (1/2) * (expectedRouting (openProfile P) hp hp' h).firstHit x i := by
  have hfair := adaptive_fair_coin_iff P hn hp hp' h hc hb hT
  constructor
  · intro hN
    obtain ⟨hσ,he,hf⟩ := hfair.mp hN
    obtain ⟨_,_,hobs⟩ := adaptive_additive_behavior P hn hp hp' h hc hN hb hT
    exact ⟨hσ,he,fun x ↦ (hobs x).2.2.1,hf⟩
  · exact fun ⟨hσ,he,_,hf⟩ ↦ hfair.mpr ⟨hσ,he,hf⟩

private theorem oracle_loss_le_hit (M : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget M p) (hc : Cooperates M) (i x : Fin n) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    oracleLoss M i x q hq.2 ≤ q * (expectedRouting M hp hp' h).firstHit x i := by
  simpa [oracleLoss, missingProb, mass_bernoulli_defect M i hq true] using
    adaptive_loss_le_scaled_hit M i (bernoulliDefect _ i q hq.2) hp hp' h hc x

private theorem fair_column_bound (M : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget M p) (hc : Cooperates M) (hb : 0 < b) (i : Fin n)
    (hf : gain M b c i (bernoulliDefect _ i (1/2) (by norm_num)) ≤ 0) :
    c/b ≤ (expectedRouting M hp hp' h).exposure i := by
  have hhalf : (1/2:ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have h₁ := (bernoulli_payoff_le_iff M hc hb i _ hhalf).mp (sub_nonpos.mp hf)
  have h₂ := sum_le_sum (s := univ.erase i) fun y _ ↦ oracle_loss_le_hit M hp hp' h hc i y hhalf
  rw [← mul_sum] at h₂
  unfold Routing.exposure
  linarith

/-- On a binding additive column, one payoff comparison at any interior rate forces each
peer's Bernoulli loss to equal its matrix ceiling at every defection rate. -/
theorem binding_interior_loss (M : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget M p) (hc : Cooperates M) (hb : 0 < b) (i : Fin n)
    (he : (expectedRouting M hp hp' h).exposure i = c/b)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 1)
    (hf : gain M b c i (bernoulliDefect _ i s hs.2.le) ≤ 0)
    (x : Fin n) (hx : x ≠ i) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    oracleLoss M i x q hq.2 = q * (expectedRouting M hp hp' h).firstHit x i := by
  let A := expectedRouting M hp hp' h
  have htest : s ∈ Set.Icc 0 1 := ⟨hs.1.le, hs.2.le⟩
  have hub := fun y ↦ oracle_loss_le_hit M hp hp' h hc i y htest
  have hlo := (bernoulli_payoff_le_iff M hc hb i _ htest).mp (sub_nonpos.mp hf)
  have hfair : oracleLoss M i x s htest.2 = s * A.firstHit x i := by
    apply (sum_eq_sum_iff_of_le (fun y (_ : y ∈ univ.erase i) ↦ hub y)).mp _ x
      (mem_erase.mpr ⟨hx, mem_univ _⟩)
    apply (sum_le_sum fun y _ ↦ hub y).antisymm
    rw [← mul_sum]
    change s * A.exposure i ≤ _
    rwa [he, mul_comm]
  exact interior_loss_transfer M hp hp' h hc i x hs hfair hq

/-- On a binding additive column, a single fair payoff comparison forces each
peer's Bernoulli loss to equal its matrix ceiling at every defection rate. -/
theorem binding_fair_loss (M : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget M p) (hc : Cooperates M) (hb : 0 < b) (i : Fin n)
    (he : (expectedRouting M hp hp' h).exposure i = c/b)
    (hf : gain M b c i (bernoulliDefect _ i (1/2) (by norm_num)) ≤ 0)
    (x : Fin n) (hx : x ≠ i) {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    oracleLoss M i x q hq.2 = q * (expectedRouting M hp hp' h).firstHit x i :=
  binding_interior_loss M hp hp' h hc hb i he (s := 1/2) ⟨by norm_num,by norm_num⟩ hf x hx hq

/-- At any additive ratio, binding columns require only a fair test. Only strictly
slack columns retain the whole family of rates. -/
theorem adaptive_binding_tests_iff (M : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget M p) (hc : Cooperates M) (hb : 0 < b) :
    Nash M b c ↔ (∀ i, c/b ≤ (expectedRouting M hp hp' h).exposure i) ∧
      (∀ i, c/b =
        (expectedRouting M hp hp' h).exposure i →
        gain M b c i (bernoulliDefect _ i (1/2) (by norm_num)) ≤ 0) ∧
      ∀ i, c/b < (expectedRouting M hp hp' h).exposure i → ∀ q (hq : q ∈ Set.Icc 0 1),
        gain M b c i (bernoulliDefect _ i q hq.2) ≤ 0 := by
  refine ⟨fun hN ↦ ⟨adaptive_cost_le_exposure M hp hp' h hc hN hb,
    fun i _ ↦ sub_nonpos.mpr (hN.2 i _), fun i _ _ _ ↦ sub_nonpos.mpr (hN.2 i _)⟩, ?_⟩
  rintro ⟨hle, hf, hs⟩
  apply (nash_iff_bernoulli M hc hb).mpr
  intro i q hq
  rcases (hle i).eq_or_lt with he|hlt
  · rw [sum_congr rfl (fun x hx ↦ binding_fair_loss M hp hp' h hc hb i he.symm (hf i he)
      x (ne_of_mem_erase hx) hq), ← mul_sum, he, mul_comm]
    rfl
  · exact (bernoulli_payoff_le_iff M hc hb i q hq).mp (sub_nonpos.mp (hs i hlt q hq))

/-- At any additive ratio, test one prescribed interior rate on each binding exposure
column and all Bernoulli rates on each strictly slack column. -/
theorem adaptive_binding_interior_tests_iff (M : Profile G) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget M p) (hc : Cooperates M) (hb : 0 < b)
    (s : Fin n → ℝ) (hs : ∀ i, s i ∈ Set.Ioo 0 1) :
    Nash M b c ↔ (∀ i, c/b ≤ (expectedRouting M hp hp' h).exposure i) ∧
      (∀ i, c/b = (expectedRouting M hp hp' h).exposure i →
        gain M b c i (bernoulliDefect _ i (s i) (hs i).2.le) ≤ 0) ∧
      ∀ i, c/b < (expectedRouting M hp hp' h).exposure i → ∀ q (hq : q ∈ Set.Icc 0 1),
        gain M b c i (bernoulliDefect _ i q hq.2) ≤ 0 := by
  constructor
  · intro hN
    exact ⟨adaptive_cost_le_exposure M hp hp' h hc hN hb, fun i _ ↦ sub_nonpos.mpr (hN.2 i _),
      fun i _ _ _ ↦ sub_nonpos.mpr (hN.2 i _)⟩
  · rintro ⟨hle, hbind, hslack⟩
    apply (nash_iff_bernoulli M hc hb).mpr
    intro i q hq
    rcases (hle i).eq_or_lt with he | hlt
    · rw [sum_congr rfl (fun x hx ↦ binding_interior_loss M hp hp' h hc hb i he.symm
        (hs i) (hbind i he) x (ne_of_mem_erase hx) hq), ← mul_sum, he, mul_comm]
      rfl
    · exact (bernoulli_payoff_le_iff M hc hb i q hq).mp (sub_nonpos.mp (hslack i hlt q hq))

/-- At the universal additive threshold, deterring one fair replacement per player
is both necessary and sufficient, including for adaptive honest programs. -/
theorem adaptive_single_test_iff (P : Profile G) (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hb : 0 < b) (hT : c/b = threshold n p) :
    Nash (openProfile P) b c ↔ ∀ i,
      gain (openProfile P) b c i (bernoulliDefect _ i (1/2) (by norm_num)) ≤ 0 := by
  let M := openProfile P
  let A := expectedRouting M hp hp' h
  refine ⟨fun hN i ↦ sub_nonpos.mpr (hN.2 i _), fun hf ↦ ?_⟩
  have hle (i) := fair_column_bound M hp hp' h hc hb i (hf i)
  obtain ⟨σ,hσ⟩ := (A.additive_critical_iff (by simpa using hn)).mp fun i ↦ by
    rw [Fintype.card_fin, ← hT]
    exact hle i
  have he (i) : A.exposure i = c/b := by simpa [hT] using A.exposure_of_on_cycle hσ i
  apply (adaptive_binding_tests_iff M hp hp' h hc hb).mpr
  exact ⟨hle, fun i _ ↦ hf i, fun i hi ↦ False.elim ((he i).not_gt hi)⟩

/-- One prescribed interior rate per player suffices at the universal additive price. -/
theorem adaptive_interior_test_iff (P : Profile G) (hn : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
    (h : ExpectedBudget (openProfile P) p) (hc : Cooperates (openProfile P))
    (hb : 0 < b) (hT : c/b = threshold n p) (s : Fin n → ℝ) (hs : ∀ i, s i ∈ Set.Ioo 0 1) :
    Nash (openProfile P) b c ↔ ∀ i,
      gain (openProfile P) b c i (bernoulliDefect _ i (s i) (hs i).2.le) ≤ 0 := by
  let M := openProfile P
  let A := expectedRouting M hp hp' h
  refine ⟨fun hN i ↦ sub_nonpos.mpr (hN.2 i _), fun htest ↦ ?_⟩
  have hlo i := (bernoulli_payoff_le_iff M hc hb i (s i) ⟨(hs i).1.le,(hs i).2.le⟩).mp
    (sub_nonpos.mp (htest i))
  have hle (i) : c/b ≤ A.exposure i := by
    have hh := sum_le_sum (s := univ.erase i) fun y _ ↦
      oracle_loss_le_hit M hp hp' h hc i y (show s i ∈ Set.Icc 0 1 from ⟨(hs i).1.le,(hs i).2.le⟩)
    rw [← mul_sum] at hh
    exact le_of_mul_le_mul_left ((mul_comm _ _).trans_le ((hlo i).trans hh)) (hs i).1
  obtain ⟨σ,hσ⟩ := (A.additive_critical_iff (by simpa using hn)).mp fun i ↦ by
    rw [Fintype.card_fin, ← hT]; exact hle i
  have he (i) : A.exposure i = c/b := by simpa [hT] using A.exposure_of_on_cycle hσ i
  apply (nash_iff_bernoulli M hc hb).mpr
  intro i q hq
  rw [sum_congr rfl (fun x hx ↦ binding_interior_loss M hp hp' h hc hb i (he i)
    (hs i) (htest i) x (ne_of_mem_erase hx) hq), ← mul_sum, ← he i, mul_comm]
  rfl

end ProgramEquilibrium
