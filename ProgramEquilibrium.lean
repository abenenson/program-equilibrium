module

public import ProgramEquilibrium.Game
public import ProgramEquilibrium.Results
public import ProgramEquilibrium.CycleRouting
public import ProgramEquilibrium.Extremal
public import ProgramEquilibrium.UnanimityThreshold
public import ProgramEquilibrium.AdaptiveBehavior
public import ProgramEquilibrium.Quorum
public import ProgramEquilibrium.AdaptiveClassification
public import ProgramEquilibrium.PivotalBenefit
public import ProgramEquilibrium.Spoilage
public import ProgramEquilibrium.GraphBenefitPrice
public import ProgramEquilibrium.BindingPolynomial
public import ProgramEquilibrium.InflowCuts
public import ProgramEquilibrium.RoutingReduction
public import ProgramEquilibrium.DisjointCycles
public import ProgramEquilibrium.PatientLimit
public import ProgramEquilibrium.SetBenefit

/-! # Program equilibrium on call networks

For one-call additive incentives, import `ProgramEquilibrium.CopyCycle` or
`ProgramEquilibrium.Extremal`. For adaptive payoff tests use
`ProgramEquilibrium.AdaptiveClassification`. The price of a monotone symmetric benefit
is in `ProgramEquilibrium.GraphBenefitPrice`; `ProgramEquilibrium.MixedBenefit` gives
exact four-player examples. `ProgramEquilibrium.Examples` applies the copy-cycle theorem
to a three-player game. Import `ProgramEquilibrium.Certificates` for the worked examples and census.
-/
