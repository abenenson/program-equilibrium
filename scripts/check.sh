#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."

shopt -s globstar
targets=(ProgramEquilibrium)
for source in ProgramEquilibrium/**/*.lean; do
  module=${source%.lean}
  targets+=("${module//\//.}")
done
lake build --wfail "${targets[@]}"
lake env lean -DautoImplicit=false -DwarningAsError=true scripts/StatementCheck.lean

log=$(mktemp)
trap 'rm -f -- "$log"' EXIT
lake env lean -DautoImplicit=false -DwarningAsError=true Verify.lean 2>&1 | tee "$log"

python3 - "$log" <<'PY'
from pathlib import Path
import re
import sys

expected = {
    "call_network_theorem", "extremal", "admissibility", "marginal_reduction", "subcall_mass_eq_mass",
    "result_mass_graft",
    "Sustains.cost_le_threshold",
    "Sustains.cost_le_circumference_gap", "divergence_replace_eq_first_hit", "prob_false_replace_eq_first_hit",
    "Routing.sum_exposure_eq_iff_on_cycle", "Routing.exists_critical_routing_iff", "strict_gap", "sustains_at_threshold_iff",
    "gain_eq_exposures", "sustains_copy_cycle",
    "Routing.coverage_le_off_diagonal", "Routing.exists_aggregate_le",
    "Routing.exists_common_aggregate_le", "Routing.critical_aggregate_iff",
    "Routing.FlatTransform.equality_without_cycle",
    "Routing.additive_critical_iff", "joint_mass_eq_prod", "sustains_unanimity_iff",
    "SustainsUnanimity.cost_le_threshold", "sustains_unanimity_copy_cycle",
    "sustains_unanimity_at_threshold_iff", "unanimity_strict_gap",
    "Routing.WeakCaller.split_budget", "Routing.WeakCaller.split_exposure",
    "Routing.WeakCaller.single_successor_bound", "Routing.WeakCaller.single_successor_attains",
    "entry_prob_replace",
    "sub_entry_by_with_callers",
    "direct_occupation_step",
    "entry_le_direct_calls",
    "entry_le_first_hit",
    "gain_defect_ge_entry",
    "adaptive_price_bound",
    "adaptive_unanimity_bound",
    "adaptive_graph_bounds",
    "adaptive_graph_price_attained",
    "adaptive_unanimity_price_attained",
    "AdaptiveExample.calls",
    "adaptive_additive_rigidity",
    "adaptive_unanimity_rigidity",
    "first_call_add_later_le",
    "single_call_of_later_zero",
    "loss_after_c_eq_zero",
    "adaptive_behavior_of_saturation",
    "adaptive_additive_behavior",
    "adaptive_unanimity_behavior",
    "missing_mean_le_quadratic",
    "exists_sustains_quorum_iff",
    "Routing.mean_exposure_le_sub_gap",
    "Routing.mean_exposure_le_circumference_gap",
    "Routing.mean_exposure_le_orbit_gap",
    "Routing.cycle_length_bound_of_nonham",
    "Routing.circumference_gap_ge",
    "Routing.two_cycles_price",
    "Routing.four_circumference_gap",
    "graph_price_le_circumference_gap",
    "adaptive_circumference_prices",
    "Routing.price_le_of_cut",
    "Sustains.cost_le_sub_gap",
    "Sustains.cost_le_of_not_strongly_connected",
    "adaptive_cost_le_sub_gap",
    "adaptive_cost_le_of_cut",
    "oracle_substitution",
    "bernoulli_dominates",
    "nash_iff_bernoulli",
    "unanimity_nash_iff_bernoulli",
    "adaptive_loss_le_scaled_hit",
    "fair_test_transfer",
    "adaptive_additive_at_threshold_iff",
    "FourCensus.has_cycle_iff",
    "FourCensus.labelled_census",
    "FourCensus.price_intervals",
    "FourCensus.all_nonham_price_le",
    "FourCensus.adaptive_cost_le",
    "FourCensus.adaptive_cost_le_of_loopless",
    "FourCensus.network_encode",
    "sustains_benefit_iff_payoff",
    "exists_sustains_own_quorum_iff",
    "exists_sustains_own_unanimity_iff",
    "zero_on_every_graph_iff",
    "convex_on_thinned_loss",
    "concave_on_thinned_loss",
    "sustains_benefit_iff_thinning",
    "submodular_price",
    "sustains_benefit_supermodular_iff",
    "sustains_benefit_supermodular_copy_cycle",
    "Routing.exists_column_prefix_le",
    "Routing.exists_strict_column",
    "Routing.column_loss_deficit",
    "SustainsBenefit.supermodular_ceiling",
    "positive_top_iff_nonconstant",
    "supermodular_at_threshold_iff",
    "supermodular_strict_gap",
    "SustainsBenefit.spoilage_ceiling",
    "spoilage_at_threshold_iff",
    "adaptive_spoilage_gap_of_deficit",
    "Routing.critical_spoilage_iff",
    "Routing.WeakCaller.unequal_budget_prices",
    "RetryExample.retry_counterexample",
    "TriangleRecovery.triangle_separation",
    "AsymmetricTriangle.asymmetric_prices",
    "BranchingTriangle.Draw.branching_detection",
    "adaptive_benefit_iff_payoff",
    "AdaptiveBenefit.thinning",
    "adaptive_copy_dominates",
    "adaptive_graph_optima_real",
    "adaptive_benefit_prices_iff",
    "adaptive_flat_price",
    "adaptive_zero_on_every_graph_iff",
    "adaptive_quorum_price",
    "adaptive_inclusive_quorums",
    "adaptive_marginal_ceiling",
    "adaptive_marginal_circumference_gap",
    "adaptive_supermodular_ceiling",
    "adaptive_supermodular_gap",
    "adaptive_curvature_cycle",
    "adaptive_fair_coin_iff",
    "adaptive_two_tests_iff",
    "entry_eq_hit_of_fair_loss",
    "interior_loss_transfer",
    "binding_fair_loss",
    "binding_interior_loss",
    "adaptive_binding_tests_iff",
    "adaptive_binding_interior_tests_iff",
    "adaptive_single_test_iff",
    "adaptive_interior_test_iff",
    "unit_inflow_eq_cut",
    "Routing.exists_loopless_same_hits",
    "Routing.hit_by_error",
    "truncated_graph_price_error",
    "small_budget_flow_bounds",
    "graph_price_small_budget_limit",
    "patient_price_lower",
    "patient_price_iff",
    "TriangleExtremum.pair_sink_price_iff",
    "TriangleExtremum.pair_sink_graph_price",
    "TriangleExtremum.path_graph_price",
    "TriangleExtremum.nonham_graph_max",
    "asymmetric_set_prices",
    "set_copy_iff",
    "positive_set_column_iff",
    "Routing.first_hit_pos_iff_reachable",
    "positive_set_price_iff",
    "benefit_iff_bernoulli",
    "adaptive_concave_graph_price_iff",
    "adaptive_monotone_graph_price",
    "MixedBenefit.interior_rate",
    "thinned_binomial_moment",
    "exists_monotone_polynomial_loss",
    "MixedBenefit.half_rate_graph_price",
    "MixedBenefit.split_beats_cycles",
    "MixedBenefit.split_forced",
    "MixedBenefit.single_successor_ceiling",
    "adaptive_convex_graph_price_iff",
    "adaptive_unanimity_explicit_gap",
    "adaptive_supermodular_saturation",
    "adaptive_supermodular_behavior",
    "Routing.uniform_triangle_exposure",
    "Examples.triangle_equilibrium",
    "Routing.uniform_triangle_unanimity",
    "Routing.inward_star_exposure",
    "Routing.triangle_loss_curves",
    "Routing.uniform_four_exposure",
}
axiom = r"(?:propext|Classical\.choice|Quot\.sound)"
allowed = rf"depends on axioms:\s*\[\s*{axiom}(?:\s*,\s*{axiom})*\s*\]"
report = rf"'ProgramEquilibrium\.([\w.]+)'\s+(?:{allowed}|does not depend on any axioms)"
names = []
# Lean can wrap a list of axioms across lines. Each new report starts with a quoted name.
for entry in re.split(r"\n(?=')", Path(sys.argv[1]).read_text().strip()):
    match = re.fullmatch(report, entry.strip())
    if not match:
        sys.exit(f"Invalid axiom report: {entry!r}")
    names.append(match[1])
if sorted(names) != sorted(expected):
    sys.exit(f"Expected exactly one report per headline. Got {len(names)}: {names}")
paper = Path("paper/call-networks.tex").read_text()
table = paper.split(r"\label{tab:decl}", 1)[1].split(r"\end{longtable}", 1)[0]
documented = [name.replace(r"\_", "_") for name in re.findall(r"\\texttt\{([^{}]+)\}", table)]
if sorted(documented) != sorted(names):
    missing = sorted(set(names) - set(documented))
    extra = sorted(set(documented) - set(names))
    duplicates = sorted({name for name in documented if documented.count(name) > 1})
    sys.exit(f"Declaration table differs from the audit: missing={missing}, extra={extra}, duplicates={duplicates}")
print(f"Verified {len(names)} headline axiom reports and their entries in Table 2.")
PY

python3 scripts/check_networks.py
python3 -B scripts/certify_gaps.py
