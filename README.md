# Program equilibrium on call networks

[![Lean CI](https://github.com/abenenson/program-equilibrium/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/program-equilibrium/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/program-equilibrium)](https://github.com/abenenson/program-equilibrium/releases/latest)

**How costly a contribution can reciprocal simulation sustain?**

Each player installs a program. Before it acts, a program may call the program of a neighbor on a fixed call graph and see the action that program returns. Reciprocity is then easy to write: with probability 1 − p contribute, and with probability p call your successor and copy its answer. A player who switches to defection passes that defection back along every chain of copied answers that reaches it, and those players stop contributing too. Under this policy a chain of calls reaches depth k with probability pᵏ, so every honest chain stops almost surely. The same call budget 0 < p < 1 makes it less likely that a defection travels farther along the cycle.

This repository determines exactly how much cooperation that reciprocity can sustain. The equilibrium bounds allow every unilateral program replacement, including one that calls anyone, calls repeatedly or never halts. Lean verifies every numbered result in the paper.

> **Theorem.** Let n ≥ 2 players each pay c to contribute, giving b > 0 to every other player, with call budget p. Full cooperation is a program equilibrium only if c/b ≤ Tₙ(p) = p + p² + ⋯ + pⁿ⁻¹. This bound is attained exactly when the call graph has a directed Hamiltonian cycle, and at c/b = Tₙ(p) every sustaining one-call policy copies around such a cycle. Adaptive programs that call only along the graph, with at most p expected direct calls per honest invocation in all-honest play, do no better.

[Lean: price bound and equality](ProgramEquilibrium/Extremal.lean#L28) · [Cycle attainment](ProgramEquilibrium/CopyCycle.lean#L117) · [Adaptive transfer](ProgramEquilibrium/AdaptiveCurvature.lean#L16)

![Three four-player call networks: a directed 4-cycle sustaining 7/8, the complete graph with uniform routing sustaining 3/4, and the best graph without a spanning cycle sustaining between 0.58660 and 0.58661](paper/routings.png)

**Figure.** Four players at p = 1/2. Copying around a cycle sustains c/b = 7/8. Calling a uniformly random peer sustains only 3/4. On the best four-player graph without a spanning cycle (`2fd` in the four-player table below), the optimal routing sustains between 0.58660 and 0.58661.

The library goes well beyond the additive game.

- **Every monotone public good.** For any benefit that rises with the number of contributors, with independent root runs, a copy policy attains the exact best price on each graph. Concave and convex benefits have closed-form universal prices, which a spanning copy cycle attains.
- **When cycles lose.** For a benefit with mixed returns to scale, splitting calls between two peers can beat every spanning cycle, even with identical benefits and equal budgets. The paper's witness has four players at p = 1/10.
- **How far below.** On a graph without a Hamiltonian cycle, the additive price falls below the universal price by at least an explicit amount that depends on its longest cycle. The shortfall can still be exponentially small. As the budget tends to zero, the additive price divided by the budget tends to an explicit cut ratio. As the budget tends to one, the additive price tends to n − 1 exactly on strongly connected graphs.
- **Testing an equilibrium.** For a fully cooperating profile within the call budget, Nash reduces to deterring one family of replacements: defect immediately with probability q and otherwise contribute, at every rate q. At the universal additive price, one interior rate per player suffices.
- **Small cases.** The best three-player price without a Hamiltonian cycle has a closed form, and a kernel-checked census at p = 1/2 covers all 4,096 labelled loopless four-player graphs.

## Paper

**Program equilibrium on call networks.** Adam Benenson, 2026. [PDF](paper/call-networks.pdf) · [LaTeX source](paper/call-networks.tex)

Lean verifies every numbered result in the paper. Appendix C maps each result to its declarations, and the paper labels the few consequences it proves only in writing. To cite this work, use GitHub's *Cite this repository* button or the entry below.

```bibtex
@misc{benenson2026callnetworks,
  author       = {Adam Benenson},
  title        = {Program equilibrium on call networks},
  year         = {2026},
  howpublished = {\url{https://github.com/abenenson/program-equilibrium}},
  note         = {Paper and Lean formalization, version 1.0.0}
}
```

## Build

With the pinned Lean 4.36.0 toolchain and Python 3.10 or later, run these commands from the repository root.

~~~sh
lake exe cache get
bash scripts/check.sh
~~~

The script builds with warnings fatal, checks the axioms of 169 declarations, matches their names against Table 2, and independently reruns the rational certificate scripts. [Check script](scripts/check.sh) · [Counted declarations](Verify.lean)

To use the library from another Lean project, add this dependency to its `lakefile.toml`.

~~~toml
[[require]]
name = "program-equilibrium"
git = "https://github.com/abenenson/program-equilibrium"
rev = "v1.0.0"
~~~

## Model

A directed edge permits a call. Each player's action comes from a fresh root invocation of its installed program, independently across players. A program sees its private state and the one-bit replies to its calls. A simulated invocation starts in the same state and has the same eventual return law as a root. A player pays $c$ upon contributing. Returning defection or diverging contributes zero. In the additive game every other player earns $b>0$ per contribution.

A one-call honest policy draws a contingent plan. It stops, or asks one out-neighbor and chooses its action from the reply. Its call probability is at most a real $0<p<1$. An adaptive honest program can use earlier replies to decide whom to ask next. Its budget bounds the expected number of direct calls per fresh invocation **in all-honest play**. A unilateral replacement may call anyone, including itself, call repeatedly, or diverge. Full cooperation requires contribution almost surely at every root. Nash means that every unilateral replacement has weakly smaller expected payoff. [Machine](ProgramEquilibrium/Machine.lean) · [Payoffs and Nash](ProgramEquilibrium/Game.lean) · [Expected direct calls](ProgramEquilibrium/DirectCalls.lean)

## Results

### Additive price, equality and the graph gap

Let $A$ be a routing on $n\ge2$ players with row sums at most $p$. Write $H^A_{xi}$ for the probability that a walk from $x$ hits $i$ before stopping. Its column exposure is $e_i(A)=\sum_{x\ne i}H^A_{xi}$. The best sustainable additive ratio on a graph is $V_{\mathrm{add}}(G,p)=\max_A\min_i e_i(A)$. The maximum runs over routings supported on its edges. At $c/b=T_n(p)$ each sustaining one-call profile uses one spanning cycle. Each player stops and contributes with probability $1-p$, or calls its successor and copies the returned action with probability $p$. [Price bound](ProgramEquilibrium/Extremal.lean#L28) · [Policy equality](ProgramEquilibrium/Extremal.lean#L35) · [Cycle attainment](ProgramEquilibrium/CopyCycle.lean#L117) · [Incentive constraint](ProgramEquilibrium/CopyCycle.lean#L67)

If $1\le L<n$ bounds the longest directed cycle, including $L=1$ for an acyclic graph, the price falls below $T_n(p)$ by at least

$$
\Delta_{n,L}(p)=\frac1n\min_{1\le k\le L}k(p^k-p^n).
$$

Every non-Hamiltonian graph with $n\ge2$ admits $L=n-1$. At four players and $p=1/2$ this gives a deficit of $3/64$. A nonempty proper set $S$ with no incoming edges gives the additional ceiling $T_{|S|}(p)$. [Circumference gap](ProgramEquilibrium/CircumferenceGap.lean) · [Adaptive prices](ProgramEquilibrium/AdaptivePrice.lean#L206) · [Cut bound](ProgramEquilibrium/CutBound.lean)

For three players the maximum non-Hamiltonian price is the larger of $p(1+p)/(2-p^2)$ for a bidirected path and $(3-\sqrt{9-8p})/2$ for a pair with a common sink. As the budget tends to zero, the first-order price coefficient is the optimal uniform incoming demand in a unit-capacity flow. As it tends to one, the price tends to $n-1$ exactly on strongly connected graphs. At fixed budget two disjoint $m$-cycles have exact price $T_m(p)$ on $2m$ vertices, ruling out an inverse-polynomial lower bound on the non-Hamiltonian deficit. [Patient limit](ProgramEquilibrium/PatientLimit.lean) · [Two-cycle price](ProgramEquilibrium/DisjointCycles.lean) · [Three-player extremum](ProgramEquilibrium/TriangleExtremum.lean) · [Budget and horizon bounds](ProgramEquilibrium/RoutingReduction.lean)

### Adaptive programs and the fair-coin test

For a budgeted, fully cooperating one-call profile in the additive game, let $q,r$ be the probabilities of defection and divergence at the replaced root. Its gain is at most $(q+r)$ times the gain from constant defection and equals $q$ times that gain when $r=0$. Allowing arbitrary replacements therefore gives the same optimal price as testing constant defection. [Gain identity](ProgramEquilibrium/DeviationGain.lean) · [Termination equivalence](ProgramEquilibrium/HonestReturn.lean#L187)

For adaptive honest programs let $A_{xj}$ be the all-honest expected number of direct calls to $j$ from $x$. A replacement at $i$ that immediately defects at rate $s$ costs each other root at most $s H^A_{xi}$ in contribution probability. Copying on $A$ realizes those losses exactly, transferring any sustained price for a monotone count benefit to a one-call profile. For an individual profile the **actual** Bernoulli losses at all rates suffice to test Nash. [Transfer and real-routing realization](ProgramEquilibrium/AdaptiveCurvature.lean#L16) · [Exact Bernoulli test](ProgramEquilibrium/AdaptiveBenefit.lean)

At the universal additive price, **one payoff comparison per player at any prescribed interior defection rate suffices** for a budgeted, fully cooperating profile. In equilibrium at this universal price, $A=pP_\sigma$ for a spanning cycle, and in all-honest play each root calls its successor once with probability $p$ and otherwise makes zero calls. After a contributing reply it contributes almost surely. Against a constantly defecting successor its contribution probability is $1-p$. Further calls can occur after an off-path reply. Retrying and copying the second answer passes the first-call conditions but fails the fair-coin test. [Classification](ProgramEquilibrium/AdaptiveClassification.lean) · [First-call laws](ProgramEquilibrium/AdaptiveBehavior.lean) · [Retry example](ProgramEquilibrium/RetryExample.lean)

At any additive ratio $r=c/b$, Nash requires $r\le e_i(A)$ at every target. Given these inequalities, Nash holds exactly when each binding column passes one chosen interior test and each strictly slack column passes all Bernoulli tests. For example, at $p=1/2$ the bidirected three-player path attains its own price of $3/7$ with an equally split call budget at the center. [Binding-column test](ProgramEquilibrium/AdaptiveClassification.lean#L187) · [Three-player path price](ProgramEquilibrium/TriangleExtremum.lean#L169)

### One target for every convex transform

One target $i$ works simultaneously for every nondecreasing convex $g$ on $[0,p]$ with $g(0)=0$:

$$
\sum_{x\ne i}g(H^A_{xi})\le \sum_{d=1}^{n-1}g(p^d).
$$

If $g(p^{n-1})>0$, equality of the least column with the right-hand side forces full-budget routing on one spanning cycle. For $g(u)=\max(0,u-p^2)$, two disjoint full-budget two-cycles attain equality as well. [Common target](ProgramEquilibrium/ColumnMajorization.lean#L197) · [Rigidity](ProgramEquilibrium/ConvexExposure.lean) · [Flat transform](ProgramEquilibrium/FlatTransform.lean)

### Which public goods can sustain cooperation?

Let $\mathcal D_f(h)$ denote the expected loss of a nondecreasing benefit $f(j)$ when peers independently fail with probabilities $h$. Write $h_i^A=(H^A_{xi})_{x\ne i}$, and $w=f(n-1)-f(n-2)$. On every graph the exact price is

$$
V_f(G,p)=\max_A\min_i\min_{0\le s\le1}\frac{\mathcal D_f(s h_i^A)}s.
$$

At zero the quotient takes its continuous value $w e_i(A)$. Both extrema are attained, and a copy policy realizes the price. [Exact graph price](ProgramEquilibrium/GraphBenefitPrice.lean#L94)

- **Decreasing marginal benefits.** For discretely concave $f$ the exact graph price is $wV_{\mathrm{add}}(G,p)$. The limiting rate $s\downarrow0$ binds on any optimizing copy routing. If the circumference is at most $L<n$, the price is at most $w(T_n(p)-\Delta_{n,L}(p))$. This ceiling holds for every nondecreasing count benefit. [Marginal circumference bound](ProgramEquilibrium/AdaptiveCurvature.lean#L217)
- **Increasing marginal benefits.** For discretely convex $f$ constant defection binds. The exact graph price is $\max_A\min_i \mathcal D_f(h_i^A)$, and the sharp universal price is $\mathcal D_f(p,p^2,\ldots,p^{n-1})$. In both curvature classes a spanning copy cycle attains the universal price. For $w>0$ equality forces the all-honest expected routing onto a cycle, and also determines the plan distribution in the one-call class. Convex equality gives the same all-honest first-call laws as additive equality. [Concavity and equality](ProgramEquilibrium/AdaptiveCurvature.lean#L160) · [Convex graph price](ProgramEquilibrium/GraphBenefitPrice.lean#L125)
- **Unanimity and spoilage.** If each missing peer spoils the public good independently with probability $\lambda\in(0,1]$, the sharp universal price is $U_\lambda=1-\prod_{d=1}^{n-1}(1-\lambda p^d)$. The non-Hamiltonian ceiling is $1-(1-U_\lambda)\exp(\lambda\Delta_{n,L}(p))$. Unanimity is $\lambda=1$. A recovery policy on three players passes unanimity at $5/8$ and additive Nash at $5/8$, and fails additive Nash at its universal price $3/4$. [Spoilage gap](ProgramEquilibrium/Spoilage.lean) · [Recovery triangle](ProgramEquilibrium/TriangleRecovery.lean)
- **Quorums.** The price vanishes on every graph exactly when $w=0$. For a quorum of $k\le n-2$ peers, a rare defector saves cost to first order while losing the benefit requires at least two other failures. If the beneficiary also counts, the price is zero through $k=n-1$ and one for $k=n$. [Adaptive quorum prices](ProgramEquilibrium/AdaptiveCurvature.lean#L114)
- **Mixed curvature.** On the four-cycle at $p=1/2$, any prescribed interior rate can be uniquely binding. For one benefit the unique rate is $1/2$ and the graph price is $105/128$. With identical benefits and equal budgets $p=1/10$, a split routing on the complete four-player graph sustains more than $0.11045$, above the full-budget spanning-cycle price $0.110445$. Every optimizer, including an adaptive optimizer’s all-honest expected matrix, splits at least one row. [Exact witnesses](ProgramEquilibrium/MixedBenefit.lean)

Player-specific costs, caps, and monotone benefits depending on contributor identities also admit an exact copy-routing test. A strictly positive common cost is attainable precisely when each player has an individually pivotal voter who can reach it through positive-budget callers. [Set benefits](ProgramEquilibrium/SetBenefit.lean)

### Four-player additive prices

Every fully cooperating adaptive additive equilibrium on a non-Hamiltonian loopless four-player graph at $p=1/2$ satisfies $c/b\le 0.58661$. Import `ProgramEquilibrium.FourNetwork` to apply the bound directly to an irreflexive edge relation. `ProgramEquilibrium.Certificates` collects the optional examples and census. [Equilibrium bound](ProgramEquilibrium/FourNetwork.lean)

~~~lean
import ProgramEquilibrium.FourNetwork

open ProgramEquilibrium

example {G : Network 4} (hg : ∀ i, ¬ G i i) (hG : ¬ ∃ σ, SpanningCycle G σ)
    (P : Profile G) {b c : ℝ} (hb : 0 < b) (h : ExpectedBudget (openProfile P) (1/2))
    (hc : Cooperates (openProfile P)) (hn : Nash (openProfile P) b c) :
    c/b ≤ 58661/100000 :=
  FourCensus.adaptive_cost_le_of_loopless hg hG P hb h hc hn
~~~

At $p=1/2$ the Hamiltonian threshold is $7/8=0.875$. Kernel-checked rational certificates give upper and lower bounds on the **best sustainable ratio** for
each maximal loopless non-Hamiltonian graph up to relabelling. The intervals apply to adaptive profiles. Multiplying both endpoints by $w$ gives bounds for each discretely concave benefit with last increment $w$. The table rounds lower bounds
downward and gives the exact upper bounds. The four neighbor lists in each row belong
to players 0, 1, 2 and 3 in order.

| Graph mask | Out-neighbors | Lower | Upper | Guaranteed gap from 7/8 |
| --- | --- | ---: | ---: | ---: |
| `1ff` | 123 / 023 / 013 / ∅ | 0.54175 | 0.54176 | 0.33324 |
| `27f` | 123 / 023 / 0 / 0 | 0.58322 | 0.58323 | 0.29177 |
| `2df` | 123 / 02 / 01 / 0 | 0.55160 | 0.55161 | 0.32339 |
| `2fd` | 13 / 023 / 01 / 0 | 0.58660 | 0.58661 | 0.28839 |
| `36f` | 123 / 03 / 03 / 0 | 0.53230 | 0.53231 | 0.34269 |
| `3fc` | 3 / 023 / 013 / 0 | 0.5 | 0.5 | 0.375 |
| `7ed` | 13 / 03 / 013 / 01 | 0 | 0 | 0.875 |

A rational routing that copies every answer witnesses each lower bound. For the upper
bounds, Lean verifies the row-simplex covers and their integer inequalities, or uses a source cut for the two exact prices. In `7ed` nobody can call player 2,
so a constant defection there costs that player no benefits. All 2,902 non-Hamiltonian
labelled graphs are subgraphs of relabellings of these seven representatives. The independent Python enumeration finds 74 labelled maximal masks in seven isomorphism classes.
Lean checks the 1,194 positive masks and the relabelled inclusions that transfer the table’s upper bound of 0.58661 to every negative mask. The Python scripts independently reproduce the enumeration and intervals. [Labelled census](ProgramEquilibrium/FourCensus.lean) · [Price intervals](ProgramEquilibrium/FourIntervals.lean) · [Global bound](ProgramEquilibrium/FourPriceBound.lean)

### Three-player examples

On a triangle with budgets $(1/16,1/2,1/2)$, a split routing sustains $1/4$ and every routing with one possible successor per row sustains at most $3/32$. With unequal beneficiaries and equal budgets, a split policy attains $p/(2-p)$ where one successor at player 0 gives at most $p^2$. A third example uses the entire expected budget on successor calls and two-peer conjunctions but loses additive exposure when it branches. [Unequal budgets](ProgramEquilibrium/WeakCallerPrice.lean) · [Asymmetric benefits](ProgramEquilibrium/AsymmetricTriangle.lean) · [Branching triangle](ProgramEquilibrium/BranchingTriangle.lean)

## Scope

`Routing` takes $0<p<1$. This makes the first-hit update a contraction. At zero the only feasible matrix is zero. At one a closed class away from the target can have multiple fixed points. The endpoint theorems take limits from inside the budget interval.

The graph may contain self-loops. The census uses loopless masks. Nonlinear benefits use independent root runs. Programs are mathematical probability kernels, so attaining a real price means existence of a kernel with the stated probabilities. Lean verifies the small-budget limit and identifies an attaining Hall cut. The classification of binding-rate sets from polynomial root multiplicities is given in prose. [Small-budget cuts](ProgramEquilibrium/InflowCuts.lean)

## Declarations

The worked example defines a directed triangle, exhibits its spanning permutation and applies the copy-cycle theorem at $p=1/2$, $b=1$, $c=3/4$. A consumer can check the resulting equilibrium directly. [Worked proof](ProgramEquilibrium/Examples.lean#L22)

~~~lean
import ProgramEquilibrium.Examples
#check ProgramEquilibrium.Examples.triangle_equilibrium
~~~

| Question | Lean entry points |
| --- | --- |
| What does one-call Nash require? | [nash_iff_exposure](ProgramEquilibrium/CopyCycle.lean#L67) · [Sustains.cost_le_threshold and sustains_at_threshold_iff](ProgramEquilibrium/Extremal.lean#L28) |
| Which gap applies? | [Sustains.cost_le_circumference_gap](ProgramEquilibrium/Extremal.lean) · [graphPrice and the adaptive circumference bound](ProgramEquilibrium/AdaptivePrice.lean) · [source cuts](ProgramEquilibrium/CutBound.lean) |
| How do adaptive programs transfer? | [Routing.realize and adaptive_copy_dominates](ProgramEquilibrium/AdaptiveCurvature.lean#L16) · [adaptive_single_test_iff](ProgramEquilibrium/AdaptiveClassification.lean) |
| Which graph price is attained? | [adaptive_graph_optima_real](ProgramEquilibrium/AdaptiveCurvature.lean#L39) · [adaptive_monotone_graph_price and adaptive_convex_graph_price_iff](ProgramEquilibrium/GraphBenefitPrice.lean#L94) |
| What fixes the curvature and zero-price cases? | [adaptive_zero_on_every_graph_iff and adaptive_quorum_price](ProgramEquilibrium/AdaptiveCurvature.lean#L105) · [submodular_price](ProgramEquilibrium/PivotalBenefit.lean) · [adaptive_spoilage_gap_of_deficit](ProgramEquilibrium/Spoilage.lean) |
| Where are the certificates and the bundled statement? | [FourCensus.adaptive_cost_le](ProgramEquilibrium/FourPriceBound.lean) · [call_network_theorem](ProgramEquilibrium/Extremal.lean#L90) · [Full audit](Verify.lean) |

## Related library

[policy-identification](https://github.com/abenenson/policy-identification) builds on this library's stack interpreter. It asks how many passive simulation runs it takes to identify a copy network, and with it whether a policy change pays. With independent fair signs, four runs per episode with three at one player are necessary and sufficient for three or more players.

## Related work

The two-player copy policy is Oesterheld's $\epsilon$-grounded FairBot with
$p=1-\epsilon$. Its donation-game condition is $c/b\le p$.
[Robust program equilibrium](https://doi.org/10.1007/s11238-018-9679-3)

Cooper, Oesterheld and Conitzer give both the three-player directed cycle and uniform
choice of a peer in Appendix B. They derive $\epsilon\le 1/3$ for uniform choice. Appendix H,
Theorem 12, gives a necessary payoff inequality using time-step sequences and punishment strategies.
[Characterising Simulation-Based Program Equilibria](https://doi.org/10.1609/aaai.v39i13.33501) · [Appendix B of the extended version](https://arxiv.org/html/2412.14570v2#A2)

Feinberg (2000) related Hamiltonian cycles to extreme points of a constrained polytope
of discounted occupation measures. Litvak and Ejov (2009) showed that Hamiltonian cycles
minimize the trace of the fundamental matrix. Borkar and Miclo's Theorem 2 uses the fact
that a path can discover at most one new vertex per step and that a Hamiltonian traversal
attains the hitting-time bound. Here the discovery probability is discounted by the chance
that calls continue.
[Feinberg](https://doi.org/10.1287/moor.25.1.130.15210) ·
[Litvak and Ejov](https://doi.org/10.1287/moor.1080.0351) · [Borkar and Miclo](https://doi.org/10.1016/j.jmaa.2019.123488)

Wolitzky (2013) studies how far news of a deviation spreads under network monitoring in a repeated game. Here exposure measures how many other roots a program replacement reaches in a one-shot game. Fortnow (2009) models costly computation by discounting payoffs with runtime. Here the computational constraint is an expected budget on calls by an honest invocation. [Wolitzky, *Review of Economic Studies*](https://doi.org/10.1093/restud/rds016) · [Fortnow, TARK](https://doi.org/10.1145/1562814.1562833)

## License

Copyright 2026 Adam Benenson. The project is distributed under the [Apache License, Version 2.0](LICENSE).
