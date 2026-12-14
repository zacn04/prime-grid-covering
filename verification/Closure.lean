import PrimeGrid
import Lean.Util.FoldConsts

/-!
An additional diagnostic, separate from the proofs. Walk actual types and values in the
imported kernel environment without using the precomputed axiom reports. For each root,
also check that specific intermediate declarations are present on its dependency paths.
-/

open Lean

namespace ClosureAudit

private structure Visit where
  seen : NameSet := {}
  usedAxioms : NameSet := {}

private partial def walk (env : Kernel.Environment) (n : Name) :
    StateT Visit (Except String) Unit := do
  if (← get).seen.contains n then return
  modify fun s => {s with seen := s.seen.insert n}
  let some ci := env.find? n | throw s!"Missing constant {n}"
  if let .axiomInfo _ := ci then
    modify fun s => {s with usedAxioms := s.usedAxioms.insert n}
  for d in ci.getUsedConstantsAsSet do
    walk env d

private def roots : List (Name × List Name) := [
  (`PrimeGrid.martingale, [`PrimeGrid.conditional_M, `PrimeGrid.test_avg,
    `MeasureTheory.martingale_of_setIntegral_eq_succ]),
  (`PrimeGrid.condExp_variance, [`PrimeGrid.condExp_eq_avg, `PrimeGrid.conditional_variance]),
  (`PrimeGrid.finite_maximal_pi, [`PrimeGrid.sum_hit, `PrimeGrid.conditional_F,
    `PrimeGrid.conditional_variance, `PrimeGrid.second_chain, `PrimeGrid.doob_L2,
    `PrimeGrid.law_eq_pi]),
  (`PrimeGrid.mertens, [`PrimeGrid.weight_tail, `PrimeGrid.first_mertens,
    `Chebyshev.theta_le_log4_mul_x, `Nat.factorization_factorial]),
  (`PrimeGrid.arithmetic_bound, [`PrimeGrid.mertens, `PrimeGrid.weight_tail,
    `PrimeGrid.bP_le, `PrimeGrid.AP_bound]),
  (`PrimeGrid.prime_maximal, [`PrimeGrid.finite_maximal, `PrimeGrid.project_law,
    `PrimeGrid.U_prefix, `PrimeGrid.mertens, `PrimeGrid.AP_bound,
    `MeasureTheory.lintegral_iSup]),
  (`PrimeGrid.product_asymptotic, [`PrimeGrid.dyadic_ae, `PrimeGrid.block_tendsto,
    `PrimeGrid.finite_maximal, `PrimeGrid.project_law, `PrimeGrid.sandwich]),
  (`PrimeGrid.log_asymptotic, [`PrimeGrid.product_asymptotic, `PrimeGrid.VP_log_uniform]),
  (`PrimeGrid.real_product_asymptotic, [`PrimeGrid.product_asymptotic, `PrimeGrid.floor_U,
    `PrimeGrid.floor_V]),
  (`PrimeGrid.real_log_asymptotic, [`PrimeGrid.log_asymptotic, `PrimeGrid.log_floor_uniform]),
  (`PrimeGrid.joint_asymptotics, [`PrimeGrid.maximal_eventually, `PrimeGrid.markov_dyadic,
    `MeasureTheory.ae_eventually_notMem, `PrimeGrid.sandwich, `PrimeGrid.VP_log_uniform,
    `PrimeGrid.log_floor_uniform]),
  (`PrimeGrid.real_maximal, [`PrimeGrid.floor_sup, `PrimeGrid.maximal_eventually]),
  (`PrimeGrid.General.g_mean, [`PrimeGrid.General.h_mean,
    `PrimeGrid.General.h_ae,
    `PrimeGrid.General.g_eq]),
  (`PrimeGrid.General.component_discrepancy, [`PrimeGrid.General.periodic_discrepancy,
    `PrimeGrid.General.strip_error,
    `PrimeGrid.General.family_pieces]),
  (`PrimeGrid.General.prime_frontier, [`PrimeGrid.General.survivor_frontier,
    `PrimeGrid.General.exposed_iff,
    `PrimeGrid.General.mem_cell_interior,
    `PrimeGrid.General.exposed_boundary]),
  (`PrimeGrid.General.exposure_probability, [`PrimeGrid.General.fixed_conditional,
    `PrimeGrid.General.fixed_inter,
    `PrimeGrid.General.exposed_conditional,
    `PrimeGrid.General.cutoff_product,
    `PrimeGrid.resample]),
  (`PrimeGrid.General.topological_bound, [`PrimeGrid.General.exposed_boundary,
    `PrimeGrid.General.partition_bound,
    `PrimeGrid.General.components_eq]),
  (`PrimeGrid.General.expected_topological_count, [`PrimeGrid.General.expected_components,
    `PrimeGrid.General.exposed_conditional,
    `PrimeGrid.General.survive_mean,
    `PrimeGrid.General.strict_count,
    `PrimeGrid.General.open_card,
    `PrimeGrid.General.cutoff_product,
    `PrimeGrid.General.grid_average]),
  (`PrimeGrid.General.prime_condExp_hit, [`PrimeGrid.General.project_avg,
    `PrimeGrid.General.sum_hit,
    `PrimeGrid.test_avg]),
  (`PrimeGrid.General.prime_condExp_F, [`PrimeGrid.General.conditional_F,
    `PrimeGrid.General.mean_hit,
    `PrimeGrid.project_law]),
  (`PrimeGrid.General.prime_condExp_variance, [`PrimeGrid.General.conditional_variance,
    `PrimeGrid.General.integral_actual_le,
    `PrimeGrid.General.hit_bound,
    `PrimeGrid.centered_bound]),
  (`PrimeGrid.General.prime_martingale, [`PrimeGrid.General.MP_test,
    `PrimeGrid.General.M_test,
    `PrimeGrid.General.conditional_M,
    `PrimeGrid.General.F_update,
    `PrimeGrid.project_law]),
  (`PrimeGrid.General.mertens_uniform, [`PrimeGrid.mertens,
    `PrimeGrid.General.log_relative_error,
    `PrimeGrid.weight_tail]),
  (`PrimeGrid.General.square_series, [`PrimeGrid.General.square_bound,
    `PrimeGrid.General.doubling,
    `PrimeGrid.General.mertens_uniform]),
  (`PrimeGrid.General.slow_series, [`PrimeGrid.General.slow_tail,
    `PrimeGrid.first_mertens,
    `PrimeGrid.General.power_difference]),
  (`PrimeGrid.General.drift_series, [`PrimeGrid.General.envelope_point,
    `PrimeGrid.General.ratio_comparison,
    `Chebyshev.eventually_primeCounting_le,
    `PrimeGrid.General.slow_bound,
    `PrimeGrid.General.square_bound]),
  (`PrimeGrid.General.finite_maximal, [`PrimeGrid.General.finite_doob,
    `PrimeGrid.doob_L2_of_test,
    `PrimeGrid.General.expected_drift,
    `PrimeGrid.General.drift_integer,
    `PrimeGrid.General.expected_components]),
  (`PrimeGrid.General.auxiliary_maximal, [`PrimeGrid.General.Dstar_series,
    `PrimeGrid.General.martingale_maximal,
    `PrimeGrid.General.finite_maximal,
    `MeasureTheory.lintegral_iSup]),
  (`PrimeGrid.General.prime_maximal, [`PrimeGrid.project_law,
    `PrimeGrid.General.X_prefix,
    `PrimeGrid.General.U_prefix,
    `PrimeGrid.General.v_prefix,
    `PrimeGrid.General.window_transfer,
    `PrimeGrid.General.finite_maximal,
    `PrimeGrid.doob_L2_of_test,
    `PrimeGrid.General.second_step,
    `PrimeGrid.General.conditional_variance,
    `PrimeGrid.General.expected_components,
    `PrimeGrid.General.grid_average,
    `PrimeGrid.General.exposed_boundary,
    `PrimeGrid.General.strict_count,
    `PrimeGrid.General.open_card,
    `PrimeGrid.General.periodic_discrepancy,
    `PrimeGrid.General.strip_error,
    `PrimeGrid.General.good,
    `PrimeGrid.General.slow_tail,
    `PrimeGrid.General.square_bound,
    `PrimeGrid.mertens]),
  (`PrimeGrid.General.product_asymptotic, [`PrimeGrid.General.subsequence_ae,
    `PrimeGrid.General.failure_series,
    `PrimeGrid.General.markov,
    `MeasureTheory.ae_eventually_notMem,
    `PrimeGrid.General.sandwich,
    `PrimeGrid.General.block_tendsto]),
  (`PrimeGrid.General.log_asymptotic, [`PrimeGrid.General.product_asymptotic,
    `PrimeGrid.General.mertens_uniform,
    `PrimeGrid.uniform_mul]),
  (`PrimeGrid.General.real_maximal, [`PrimeGrid.General.floor_sup,
    `PrimeGrid.General.floor_F,
    `PrimeGrid.General.floor_V,
    `PrimeGrid.General.maximal_eventually]),
  (`PrimeGrid.General.real_product_asymptotic, [`PrimeGrid.General.product_asymptotic,
    `PrimeGrid.General.floor_U,
    `PrimeGrid.General.floor_V]),
  (`PrimeGrid.General.real_log_asymptotic, [`PrimeGrid.General.log_asymptotic,
    `PrimeGrid.log_floor_uniform]),
  (`PrimeGrid.General.joint_asymptotics, [`PrimeGrid.General.product_asymptotic,
    `PrimeGrid.General.uniform_power,
    `PrimeGrid.General.floor_U,
    `PrimeGrid.log_floor_uniform]),
  (`PrimeGrid.General.joint_limits, [`PrimeGrid.General.joint_asymptotics,
    `PrimeGrid.General.uniform_limit])]

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).checked.get
  let allowed : NameSet := .ofList [`propext, `Classical.choice, `Quot.sound]
  -- Include private helpers and generated declarations from every project module.
  let mut project : Array Name := #[]
  let mut count : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`PrimeGrid).isPrefixOf m then
      project := project ++ data.constNames
      count := count + 1
  if project.isEmpty then throwError "No project modules found"
  let .ok (_, total) := (project.forM (walk env)).run {} | throwError "Incomplete traversal"
  for ax in total.usedAxioms do
    unless allowed.contains ax do throwError "Unexpected project axiom {ax}"
  logInfo m!"Project-wide traversal of {project.size} constants from {count} modules reached {total.seen.toArray.size} declarations. Axioms {total.usedAxioms.toArray}"
  for (root, required) in roots do
    let .ok (_, result) := (walk env root).run {} | throwError "Could not traverse {root}"
    for ax in result.usedAxioms do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {root}"
    for n in required do
      unless result.seen.contains n do throwError "Dependency {n} missing from {root}"
    logInfo m!"{root} reaches {result.seen.toArray.size} declarations, including \
      {required}. Axioms {result.usedAxioms.toArray}"

end ClosureAudit
