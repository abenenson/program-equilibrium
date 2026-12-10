module

public import ProgramEquilibrium.AdaptiveCopy
public import ProgramEquilibrium.AdaptiveLoss
public import ProgramEquilibrium.BenefitPrice

/-! # Adaptive programs and one-call implementations for monotone losses

`AdaptiveBenefit` states the expected-budget incentive condition on independent roots.
`benefit_iff_bernoulli` tests the actual losses of immediate replacements at every rate.
`AdaptiveBenefit.thinning` bounds these losses using the expected routing.
-/

@[expose] public section
namespace ProgramEquilibrium
open Set

variable {n : ℕ} {G : Network n} {b c p : ℝ}

/-- Full cooperation under the expected direct-call budget, with the saved cost of every
replacement bounded by its independent-root benefit loss. -/
def AdaptiveBenefit (P : Profile G) (voters : Fin n → List (Fin n)) (l : ℕ → ℝ)
    (p b c : ℝ) : Prop :=
  let M := openProfile P
  ExpectedBudget M p ∧ Cooperates M ∧ ∀ i (d : Program (OpenCalls n) i),
    let R := replace M i d
    c * missingProb R i ≤ b * countMean ((voters i).map (missingProb R)) l 0

/-- For distinct voters the normalized loss criterion is Nash for the original benefit. -/
theorem adaptive_benefit_iff_payoff (P : Profile G) (voters : Fin n → List (Fin n)) {m : ℕ}
    (hlen : ∀ i, (voters i).length = m) (hd : ∀ i, (voters i).Nodup) (f : ℕ → ℝ) :
    AdaptiveBenefit P voters (benefitLoss m f) p b c ↔
      ExpectedBudget (openProfile P) p ∧ Cooperates (openProfile P) ∧
      ∀ i (d : Program (OpenCalls n) i),
        symmetricPayoff (replace (openProfile P) i d) (voters i) f b c i ≤
          symmetricPayoff (openProfile P) (voters i) f b c i := by
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hc
  exact forall_congr' fun i ↦ forall_congr' fun d ↦
    benefit_incentive_iff_payoff _ hc i d voters hlen hd f

variable {voters : Fin n → List (Fin n)} {l : ℕ → ℝ}

/-- For any monotone count loss, the actual independent-root losses under immediate
Bernoulli replacements test every replacement. This comparison needs no call budget. -/
theorem benefit_iff_bernoulli (M : Profile G) (voters : Fin n → List (Fin n))
    (hb : 0 < b) (hl : Monotone l) :
    (∀ i (d : Program G i), c * missingProb (replace M i d) i ≤
      b * countMean ((voters i).map (missingProb (replace M i d))) l 0) ↔
    ∀ i s (hs : s ∈ Icc 0 1),
      c * s ≤ b * countMean ((voters i).map (fun x ↦ oracleLoss M i x s hs.2)) l 0 := by
  constructor
  · intro h i s hs
    let B := replace M i (bernoulliDefect G i s hs.2)
    have own : missingProb B i = s := by simp [B, missingProb, mass_bernoulli_defect M i hs]
    have test : c * missingProb B i ≤ b * countMean ((voters i).map (missingProb B)) l 0 :=
      h i _
    rw [own] at test
    exact test
  · intro h i d
    let R := replace M i d
    let q := missingProb R i
    have hq := missing_prob_mem R i
    let B := replace M i (bernoulliDefect G i q hq.2)
    have hd := (bernoulli_dominates M i d).2
    apply (h i q hq).trans
    apply mul_le_mul_of_nonneg_left _ hb.le
    exact count_mean_mono_prob (voters i) (q := missingProb B) (r := missingProb R)
      (fun x _ ↦ (missing_prob_mem B x).1) (fun x _ ↦ (missing_prob_mem R x).2)
      (fun x _ ↦ sub_le_sub_left (hd x) 1) (fun j _ _ ↦ hl (Nat.le_succ j))

/-- Immediate Bernoulli replacements force the thinning inequalities on the
expected call matrix, even when honest programs make multiple adaptive calls. -/
theorem AdaptiveBenefit.thinning {P : Profile G} (hp : 0 < p) (hp' : p < 1) (hb : 0 < b)
    (hl : Monotone l) (h : AdaptiveBenefit P voters l p b c) (i : Fin n) {s : ℝ}
    (hs : s ∈ Icc 0 1) :
    c/b*s ≤
      thinnedLoss ((voters i).map (fun x ↦ (expectedRouting (openProfile P) hp hp' h.1).firstHit x i)) l 0 s := by
  let M := openProfile P
  let A := expectedRouting M hp hp' h.1
  let d := bernoulliDefect (OpenCalls n) i s hs.2
  let R := replace M i d
  have own : missingProb R i = s := by simp [missingProb,R,d,mass_bernoulli_defect M i hs]
  have hi := h.2.2 i d
  change c * missingProb R i ≤ _ at hi
  rw [own] at hi
  have hle (x) : missingProb R x ≤ s * A.firstHit x i := by
    simpa only [← own] using adaptive_loss_le_scaled_hit M i d hp hp' h.1 h.2.1 x
  have hm := count_mean_mono_prob (voters i) (q := missingProb R) (r := fun x ↦ s*A.firstHit x i)
    (k := 0) (l := l) (fun x _ ↦ (missing_prob_mem R x).1)
    (fun x _ ↦ (mul_le_of_le_one_left (A.first_hit_mem x i).1 hs.2).trans (A.first_hit_mem x i).2)
    (fun x _ ↦ hle x) (fun j _ _ ↦ hl (Nat.le_succ j))
  change c/b*s ≤ thinnedLoss ((voters i).map (fun x ↦ A.firstHit x i)) l 0 s
  simp only [thinnedLoss,List.map_map,Function.comp_def]
  exact (by ring : c/b*s = c*s/b).le.trans (((div_le_iff₀ hb).mpr (by
    simpa only [mul_comm b] using hi)).trans hm)

variable {q : ℝ}

/-- The copy policy on the actual expected matrix sustains any price of the adaptive profile. -/
theorem AdaptiveBenefit.copy_policy {P : Profile G} (hp : 0 < q) (hp' : q < 1) (hb : 0 < b)
    (hl : Monotone l) (h : AdaptiveBenefit P voters l q b c) :
    let A := expectedRouting (openProfile P) (by exact_mod_cast hp : 0 < (q:ℝ))
      (by exact_mod_cast hp') h.1
    SustainsBenefit (A.copyPolicy G) voters l q b c := by
  let hr : 0 < (q:ℝ) := by exact_mod_cast hp
  let hr' : (q:ℝ) < 1 := by exact_mod_cast hp'
  let A := expectedRouting (openProfile P) hr hr' h.1
  have hg := expected_routing_supported P hr hr' h.1
  apply (sustains_benefit_iff_voter_thinning voters _ hp hp' (A.budget_copy_policy hg)
    (A.cooperates_copy_policy hg) hb hl).mpr
  rw [A.copy_routing_copy_policy hg]
  exact fun i s hs ↦ h.thinning hr hr' hb hl i hs

/-- Installing a one-call policy preserves its budget and all replacement incentives. -/
theorem adaptive_benefit_policy_program_iff (S : Policies G) :
    AdaptiveBenefit (policyProgram S) voters l q b c ↔ SustainsBenefit S voters l q b c := by
  simp only [AdaptiveBenefit,open_policy_program,ExpectedBudget,WithinBudget,direct_calls_install,
    SustainsBenefit]

/-- On every graph the attainable price sets agree, for any monotone count loss and
any choice of voter lists. No curvature assumption is required. -/
theorem adaptive_benefit_prices_iff (hp : 0 < q) (hp' : q < 1) (hb : 0 < b) (hl : Monotone l) :
    (∃ P : Profile G, AdaptiveBenefit P voters l q b c) ↔
    ∃ S : Policies G, SustainsBenefit S voters l q b c :=
  ⟨fun ⟨_,h⟩ ↦ ⟨_,h.copy_policy hp hp' hb hl⟩,
   fun ⟨S,h⟩ ↦ ⟨policyProgram S,(adaptive_benefit_policy_program_iff S).mpr h⟩⟩

end ProgramEquilibrium
