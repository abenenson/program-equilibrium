module

import ProgramEquilibrium
import ProgramEquilibrium.Certificates

/-! # Original types of the 28 restated headline theorems

Each check applies the current theorem at its original type and proves that the entire
proposition, including its outer parameters, is definitionally equal to that type. -/

private abbrev signatureOf {P : Prop} (_ : P) : Prop := P

local macro "check_statement " decl:ident " : " statement:term : command =>
  `(section
      example : $statement := $decl
      example : signatureOf (@$decl) = $statement := rfl
    end)

open ProgramEquilibrium Finset

/-! ## One-call replacement laws -/

check_statement divergence_replace_eq_first_hit :
    ∀ {n : ℕ} {G : Network n} (S : Policies G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
      (hs : WithinBudget S p) (i : Fin n) (d : Program (OpenCalls n) i) (x : Fin n),
      let P := replace (install S) i d
      divergence P x = (routing S hp hp' hs).firstHit x i * divergence P i

check_statement prob_false_replace_eq_first_hit :
    ∀ {n : ℕ} {G : Network n} (S : Policies G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
      (hs : WithinBudget S p) (_ : Cooperates (install S)) (i : Fin n)
      (d : Program (OpenCalls n) i) (x : Fin n),
      let P := replace (install S) i d
      (mass P x false).toReal = (copyRouting S hp hp' hs).firstHit x i * (mass P i false).toReal

check_statement gain_eq_exposures :
    ∀ {n : ℕ} {G : Network n} (S : Policies G) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
      (hs : WithinBudget S p) (_ : Cooperates (install S)) (b c : ℝ) (i : Fin n)
      (d : Program (OpenCalls n) i),
      let P := replace (install S) i d
      gain (install S) b c i d =
        (mass P i false).toReal * (c - b * (copyRouting S hp hp' hs).exposure i) +
        divergence P i * (c - b * (routing S hp hp' hs).exposure i)

/-! ## Adaptive additive classification -/

check_statement adaptive_fair_coin_iff :
    ∀ {n : ℕ} {G : Network n} {p b c : ℝ} (P : Profile G) (_ : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
      (h : ExpectedBudget (openProfile P) p) (_ : Cooperates (openProfile P)) (_ : 0 < b)
      (_ : c/b = threshold n p),
      let M := openProfile P
      let A := expectedRouting M hp hp' h
      Nash M b c ↔ (∃ σ, SpanningCycle G σ ∧ A.OnCycle σ) ∧
        (∀ x i, (rootEntry M x i).toReal = A.firstHit x i) ∧
        ∀ i x, x ≠ i → oracleLoss M i x (1/2) (by norm_num) = (1/2) * A.firstHit x i

check_statement adaptive_two_tests_iff :
    ∀ {n : ℕ} {G : Network n} {p b c : ℝ} (P : Profile G) (_ : 2 ≤ n) (_ : 0 < p) (_ : p < 1)
      (_ : ExpectedBudget (openProfile P) p) (_ : Cooperates (openProfile P)) (_ : 0 < b)
      (_ : c/b = threshold n p),
      let M := openProfile P
      Nash M b c ↔ ∀ i, gain M b c i (defect _ i) ≤ 0 ∧
        gain M b c i (bernoulliDefect _ i (1/2) (by norm_num)) ≤ 0

check_statement adaptive_additive_at_threshold_iff :
    ∀ {n : ℕ} {G : Network n} {p b c : ℝ} (P : Profile G) (_ : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
      (h : ExpectedBudget (openProfile P) p) (_ : Cooperates (openProfile P)) (_ : 0 < b)
      (_ : c/b = threshold n p),
      let M := openProfile P
      let A := expectedRouting M hp hp' h
      Nash M b c ↔ (∃ σ, SpanningCycle G σ ∧ A.OnCycle σ) ∧
        (∀ x i, (rootEntry M x i).toReal = A.firstHit x i) ∧
        (∀ x, laterCalls M x (fun _ ↦ 1) = 0) ∧
        ∀ i x, x ≠ i → oracleLoss M i x (1/2) (by norm_num) = (1/2) * A.firstHit x i

check_statement adaptive_binding_tests_iff :
    ∀ {n : ℕ} {G : Network n} {p b c : ℝ} (M : Profile G) (hp : 0 < p) (hp' : p < 1)
      (h : ExpectedBudget M p) (_ : Cooperates M) (_ : 0 < b),
      let A := expectedRouting M hp hp' h
      Nash M b c ↔ (∀ i, c/b ≤ A.exposure i) ∧
        (∀ i, c/b = A.exposure i → gain M b c i (bernoulliDefect _ i (1/2) (by norm_num)) ≤ 0) ∧
        ∀ i, c/b < A.exposure i → ∀ q (hq : q ∈ Set.Icc 0 1),
          gain M b c i (bernoulliDefect _ i q hq.2) ≤ 0

/-! ## Bernoulli and count-benefit tests -/

check_statement bernoulli_dominates :
    ∀ {n : ℕ} {G : Network n} (P : Profile G) (i : Fin n) (d : Program G i),
      let R := replace P i d
      let q := missingProb R i
      let B := replace P i (bernoulliDefect G i q (missing_prob_mem R i).2)
      (mass B i true).toReal = (mass R i true).toReal ∧
        ∀ x, (mass R x true).toReal ≤ (mass B x true).toReal

check_statement benefit_iff_bernoulli :
    ∀ {n : ℕ} {G : Network n} {b c : ℝ} {l : ℕ → ℝ} (M : Profile G)
      (voters : Fin n → List (Fin n)) (_ : 0 < b) (_ : Monotone l),
      (∀ i (d : Program G i), let R := replace M i d
        c * missingProb R i ≤ b * countMean ((voters i).map (missingProb R)) l 0) ↔
      ∀ i s (hs : s ∈ Set.Icc 0 1),
        c * s ≤ b * countMean ((voters i).map (fun x ↦ oracleLoss M i x s hs.2)) l 0

check_statement AdaptiveBenefit.thinning :
    ∀ {n : ℕ} {G : Network n} {b c p : ℝ} {voters : Fin n → List (Fin n)} {l : ℕ → ℝ}
      {P : Profile G} (hp : 0 < p) (hp' : p < 1) (_ : 0 < b) (_ : Monotone l)
      (h : AdaptiveBenefit P voters l p b c) (i : Fin n) {s : ℝ} (_ : s ∈ Set.Icc 0 1),
      let A := expectedRouting (openProfile P) hp hp' h.1
      c/b*s ≤ thinnedLoss ((voters i).map (fun x ↦ A.firstHit x i)) l 0 s

/-! ## Graph prices and attainment -/

check_statement adaptive_price_bound :
    ∀ {n : ℕ} {G : Network n} {p b c : ℝ} [Nonempty (Fin n)] (P : Profile G) (hp : 0 < p)
      (hp' : p < 1) (h : ExpectedBudget (openProfile P) p) (_ : Cooperates (openProfile P))
      (_ : Nash (openProfile P) b c) (_ : 0 < b),
      let A := expectedRouting (openProfile P) hp hp' h
      c / b ≤ Routing.leastExposure A.firstHit ∧
        Routing.leastExposure A.firstHit ≤ graphPrice G p

check_statement adaptive_unanimity_bound :
    ∀ {n : ℕ} {G : Network n} {p b c : ℝ} [Nonempty (Fin n)] (P : Profile G) (hp : 0 < p)
      (hp' : p < 1) (h : ExpectedBudget (openProfile P) p) (_ : Cooperates (openProfile P))
      (_ : UnanimityNash (openProfile P) b c) (_ : 0 < b),
      let A := expectedRouting (openProfile P) hp hp' h
      c / b ≤ Routing.leastUnanimity A.firstHit ∧
        Routing.leastUnanimity A.firstHit ≤ Routing.graphValue G p Routing.leastUnanimity

check_statement adaptive_graph_bounds :
    ∀ {n : ℕ} {G : Network n} {p : ℝ} [Nonempty (Fin n)] (_ : 2 ≤ n) (_ : 0 < p) (_ : p < 1),
      let T := threshold n p
      let U := unanimityThreshold n p
      let a := graphPrice G p
      let u := Routing.graphValue G p Routing.leastUnanimity
      a ≤ T ∧ u ≤ U ∧ ((¬ ∃ σ, SpanningCycle G σ) → a < T ∧ u < U)

check_statement adaptive_circumference_prices :
    ∀ {n : ℕ} {G : Network n} {p b c : ℝ} (P : Profile G) (_ : 0 < n) (_ : 0 < p) (_ : p < 1)
      (_ : ExpectedBudget (openProfile P) p) (_ : Cooperates (openProfile P)) (_ : 0 < b)
      {L : ℕ} (_ : Routing.CycleLengthBound G L),
      let δ := Routing.circumferenceGap n L p
      (Nash (openProfile P) b c → c/b ≤ threshold n p - δ) ∧
      (UnanimityNash (openProfile P) b c → c/b ≤ 1-(1-unanimityThreshold n p)*Real.exp δ)

check_statement adaptive_graph_price_attained :
    ∀ {n : ℕ} {p : ℝ} [Nonempty (Fin n)] (G : Network n) (_ : 0 < p) (_ : p < 1),
      ∃ S : Policies G, let P := openProfile (policyProgram S)
        ExpectedBudget P p ∧ Cooperates P ∧ Nash P 1 (graphPrice G p)

check_statement adaptive_unanimity_price_attained :
    ∀ {n : ℕ} {p : ℝ} [Nonempty (Fin n)] (G : Network n) (_ : 0 < p) (_ : p < 1),
      ∃ S : Policies G, let P := openProfile (policyProgram S)
        ExpectedBudget P p ∧ Cooperates P ∧
          UnanimityNash P 1 (Routing.graphValue G p Routing.leastUnanimity)

check_statement adaptive_graph_optima_real :
    ∀ {n : ℕ} {p : ℝ} [Nonempty (Fin n)] (G : Network n) (_ : 0 < p) (_ : p < 1),
      (∃ S : Policies G, let M := openProfile (policyProgram S)
        ExpectedBudget M p ∧ Cooperates M ∧ Nash M 1 (graphPrice G p)) ∧
      (∃ S : Policies G, let M := openProfile (policyProgram S)
        ExpectedBudget M p ∧ Cooperates M ∧
          UnanimityNash M 1 (Routing.graphValue G p Routing.leastUnanimity))

/-! ## Curvature bounds -/

check_statement adaptive_marginal_ceiling :
    ∀ {n : ℕ} {G : Network n} {p b c : ℝ} {f : ℕ → ℝ} (_ : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
      (_ : 0 < b) (_ : Monotone f) {P : Profile G}
      (h : AdaptiveBenefit P otherVoters (benefitLoss (n-1) f) p b c),
      let w := increment (benefitLoss (n-1) f) 0
      let T := threshold n p
      let A := expectedRouting (openProfile P) hp hp' h.1
      c/b ≤ w*T ∧ ((¬ ∃ σ, SpanningCycle G σ) → c/b ≤ w*(T-Routing.uniformGap n p)) ∧
      (0 < w → c/b = w*T → ∃ σ, SpanningCycle G σ ∧ A.OnCycle σ)

check_statement adaptive_supermodular_ceiling :
    ∀ {n : ℕ} {G : Network n} {p b c : ℝ} {f : ℕ → ℝ} (_ : 2 ≤ n) (hp : 0 < p) (hp' : p < 1)
      (_ : 0 < b) (_ : Monotone f) (_ : MonotoneOn (increment f) (Set.Iio (n-1)))
      {P : Profile G} (h : AdaptiveBenefit P otherVoters (benefitLoss (n-1) f) p b c),
      let A := expectedRouting (openProfile P) hp hp' h.1
      let t := countMean (cycleColumn n p) (benefitLoss (n-1) f) 0
      c/b ≤ t ∧ (0 < increment (benefitLoss (n-1) f) 0 → c/b = t →
        ∃ σ, SpanningCycle G σ ∧ A.OnCycle σ)

check_statement adaptive_curvature_cycle :
    ∀ {n : ℕ} {G : Network n} {p : ℝ} (_ : 0 < p) (_ : p < 1) {σ : Equiv.Perm (Fin n)}
      (_ : SpanningCycle G σ),
      ∃ R : Routing (Fin n) p,
        (∀ x j, R.weight x j = if j = σ x then p else 0) ∧
        ∀ (f : ℕ → ℝ) (b c : ℝ), Monotone f → 0 < b →
        let P := policyProgram (R.copyPolicy G)
        (AntitoneOn (increment f) (Set.Iio (n-1)) →
          c/b ≤ increment (benefitLoss (n-1) f) 0 * threshold n p →
          AdaptiveBenefit P otherVoters (benefitLoss (n-1) f) p b c) ∧
        (MonotoneOn (increment f) (Set.Iio (n-1)) →
          c/b ≤ countMean (cycleColumn n p) (benefitLoss (n-1) f) 0 →
          AdaptiveBenefit P otherVoters (benefitLoss (n-1) f) p b c)

check_statement adaptive_convex_graph_price_iff :
    ∀ {n : ℕ} {p b c : ℝ} [Nonempty (Fin n)] (G : Network n) (_ : 0 < p) (_ : p < 1) (_ : 0 < b)
      (f : ℕ → ℝ) (_ : Monotone f) (_ : MonotoneOn (increment f) (Set.Iio (n-1))),
      let l := benefitLoss (n-1) f
      let score := fun H : Fin n → Fin n → ℝ ↦ univ.inf' univ_nonempty fun i ↦
        countMean ((otherVoters i).map (fun x ↦ H x i)) l 0
      (∃ P : Profile G, AdaptiveBenefit P otherVoters l p b c) ↔
        c/b ≤ Routing.graphValue G p score

check_statement submodular_price :
    ∀ {n : ℕ} {G : Network n} {p : ℝ} (_ : 2 ≤ n) (_ : 0 < p) (hp' : p < 1) {f : ℕ → ℝ}
      (_ : Monotone f) (_ : AntitoneOn (increment f) (Set.Iio (n-1))) {w : ℝ}
      (_ : w = f (n-1)-f (n-2)) (_ : 0 < w),
      let sustain := fun (S : Policies G) (b c : ℝ) ↦
        SustainsBenefit S otherVoters (benefitLoss (n-1) f) p b c
      (∀ S b c, 0 < b → sustain S b c → c/b ≤ w * threshold n p) ∧
      (∀ b c, 0 < b → c/b = w * threshold n p → ∀ S, sustain S b c ↔
        ∃ σ, ∃ hσ : SpanningCycle G σ, S = copyCycle p hp'.le σ hσ.1) ∧
      (∀ σ (hσ : SpanningCycle G σ) b c, 0 < b → c/b ≤ w * threshold n p →
        sustain (copyCycle p hp'.le σ hσ.1) b c) ∧
      ((¬ ∃ σ, SpanningCycle G σ) → ∀ S b c, 0 < b → sustain S b c →
        c/b ≤ w * (threshold n p - Routing.uniformGap n p))

/-! ## Worked examples -/

open AdaptiveExample in
check_statement AdaptiveExample.calls :
    ∀ (p : ℝ) (_ : 0 < p) (hp' : p < 1),
      let P := openProfile (programs p hp')
      (∀ x j, directCalls P x j = if x = 0 ∧ j = 1 then ENNReal.ofReal p else 0) ∧
        ExpectedBudget P p

open RetryExample in
check_statement RetryExample.retry_counterexample :
    ∀ {p b : ℝ} (_ : 0 < p) (hp' : p < 1) (_ : 0 < b),
      let P := programs p hp'.le
      Cooperates P ∧ ExpectedBudget P p ∧
      (∀ x, singleCall P x (peer x) = ENNReal.ofReal p ∧
        firstCall P x (fun _ _ ↦ 1) = ENNReal.ofReal p ∧
        laterCalls P x (fun _ ↦ 1) = 0 ∧ lossAfterC P x = 0 ∧
        (mass (replace P (peer x) (defect _ _)) x true).toReal = 1-p) ∧
      ¬ Nash P b (b*p) ∧ ¬ UnanimityNash P b (b*p)

open AsymmetricTriangle in
open Routing.WeakCaller (triangle) in
check_statement AsymmetricTriangle.asymmetric_prices :
    ∀ {p : ℝ} (_ : 0 < p) (_ : p < 1) (b : ℝ) (_ : 0 < b),
      let t := (p : ℝ)/(2-p)
      (∃ S : Policies triangle, ∀ c, SustainsBenefit S voters loss p b c ↔ c/b ≤ t) ∧
        (∀ (S : Policies triangle) c, (∃ j, ∀ k, k ≠ j → route S 0 k = 0) →
          SustainsBenefit S voters loss p b c → c/b ≤ (p : ℝ)^2) ∧ (p : ℝ)^2 < t

open TriangleRecovery (next) in
check_statement BranchingTriangle.Draw.branching_detection :
    ∀ (d : BranchingTriangle.Draw),
      Cooperates d.programs ∧ ExpectedBudget d.programs d.p ∧
      (∀ x, ∑ j, directCalls d.programs x j = ENNReal.ofReal d.p) ∧
      ∀ i, let D := replace d.programs i (defect _ i)
           let near := (mass D (next (next i)) false).toReal
           let far := (mass D (next i) false).toReal
           Terminates D ∧ near = d.a+d.s ∧ far = d.s+d.a*(d.a+d.s) ∧
             near+far = d.p+d.a*(d.a+d.s) ∧ (near+far < d.p+d.p^2 ↔ 0 < d.s) ∧
             ∀ b c, 0 < b → Nash d.programs b c → c/b ≤ near+far

open MixedBenefit in
check_statement MixedBenefit.split_beats_cycles :
    let G : Network 4 := fun x j ↦ x ≠ j
    let splitRatio : ℝ := 3188896141949480289627851/28870949358194685494198220
    SustainsBenefit (split.copyPolicy G) otherVoters (loss 555) (1/10) 1 splitRatio ∧
    ∀ (Q : Routing (Fin 4) (1/10)) (σ : Equiv.Perm (Fin 4)), Q.OnCycle σ →
      ∀ i, leastRate (Q.hitColumn i) (loss 555) = 22089/200000 ∧
        leastRate (Q.hitColumn i) (loss 555) < splitRatio

open Routing in
check_statement Routing.triangle_loss_curves :
    ∀ (Q : Routing (Fin 3) (1/2)) {σ : Equiv.Perm (Fin 3)} (_ : Q.OnCycle σ) (i : Fin 3)
      (s : ℝ),
      let loss (f : ℕ → ℝ) := thinnedLoss (Q.hitColumn i) (benefitLoss 2 f) 0 s
      loss (fun j ↦ match j with | 0 => 0 | 1 => 2 | _ => 3) = 3*s/4 + s^2/8 ∧
      loss (fun j ↦ if 2 ≤ j then 1 else 0) = 3*s/4 - s^2/8 ∧
      loss (fun j ↦ if 1 ≤ j then 1 else 0) = s^2/8
