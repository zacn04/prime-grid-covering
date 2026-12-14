import PrimeGrid

-- Definitions in the statements.
#print PrimeGrid.cell
#print PrimeGrid.hit
#print PrimeGrid.Sample
#print PrimeGrid.digit
#print PrimeGrid.law
#print PrimeGrid.past
#print PrimeGrid.U
#print PrimeGrid.F
#print PrimeGrid.factor
#print PrimeGrid.V
#print PrimeGrid.b
#print PrimeGrid.A
#print PrimeGrid.X
#print PrimeGrid.M
#print PrimeGrid.D
#print PrimeGrid.err
#print PrimeGrid.peak
#print PrimeGrid.maxErr
#print PrimeGrid.Agree
#print PrimeGrid.history
#print PrimeGrid.avg
#print PrimeGrid.primes
#print PrimeGrid.P
#print PrimeGrid.VP
#print PrimeGrid.AP
#print PrimeGrid.bP
#print PrimeGrid.L
#print PrimeGrid.Ω
#print PrimeGrid.marginal
#print PrimeGrid.μ
#print PrimeGrid.numerator
#print PrimeGrid.UP
#print PrimeGrid.FP
#print PrimeGrid.loss
#print PrimeGrid.supLoss
#print PrimeGrid.realPrimes
#print PrimeGrid.realU
#print PrimeGrid.realF
#print PrimeGrid.realV
#print PrimeGrid.realSupLoss
#print PrimeGrid.UniformNat
#print PrimeGrid.UniformReal

-- Check the precise statements, including all implicit parameters.
#check @PrimeGrid.finite_probability
#check @PrimeGrid.finite_uniform
#check @PrimeGrid.finite_independence
#check @PrimeGrid.law_eq_pi
#check @PrimeGrid.sum_hit
#check @PrimeGrid.F_step
#check @PrimeGrid.condExp_F
#check @PrimeGrid.condExp_variance
#check @PrimeGrid.martingale
#check @PrimeGrid.M_memLp
#check @PrimeGrid.integral_F
#check @PrimeGrid.second_chain
#check @PrimeGrid.doob_L2
#check @PrimeGrid.finite_maximal
#check @PrimeGrid.finite_maximal_pi
#check @PrimeGrid.empty_horizon
#check @PrimeGrid.weight_tail
#check @PrimeGrid.first_mertens
#check @PrimeGrid.mertens
#check @PrimeGrid.arithmetic_bound
#check @PrimeGrid.prime_probability
#check @PrimeGrid.uniform_digit
#check @PrimeGrid.independent_digits
#check @PrimeGrid.projection_law
#check @PrimeGrid.U_prefix
#check @PrimeGrid.prime_maximal
#check @PrimeGrid.maximal_finite
#check @PrimeGrid.dyadic_ae
#check @PrimeGrid.sandwich
#check @PrimeGrid.product_asymptotic
#check @PrimeGrid.VP_log_uniform
#check @PrimeGrid.log_asymptotic
#check @PrimeGrid.floor_U
#check @PrimeGrid.floor_V
#check @PrimeGrid.log_floor_uniform
#check @PrimeGrid.floor_sup
#check @PrimeGrid.real_maximal
#check @PrimeGrid.real_product_asymptotic
#check @PrimeGrid.real_log_asymptotic
#check @PrimeGrid.joint_asymptotics

#check @PrimeGrid.doob_L2_of_test
#print PrimeGrid.absMax

-- General-radius definitions. Inspect the geometry, normalizations and quantifiers.
#print PrimeGrid.General.cell
#print PrimeGrid.General.hit
#print PrimeGrid.General.lattice
#print PrimeGrid.General.openLattice
#print PrimeGrid.General.g
#print PrimeGrid.General.h
#print PrimeGrid.General.k
#print PrimeGrid.General.beta
#print PrimeGrid.General.choices
#print PrimeGrid.General.strictChoices
#print PrimeGrid.General.actual
#print PrimeGrid.General.Piece
#print PrimeGrid.General.Pieces
#print PrimeGrid.General.Few
#print PrimeGrid.General.components
#print PrimeGrid.General.family
#print PrimeGrid.General.deleted
#print PrimeGrid.General.point
#print PrimeGrid.General.Exposed
#print PrimeGrid.General.marks
#print PrimeGrid.General.ends
#print PrimeGrid.General.prefixSet
#print PrimeGrid.General.distEdge
#print PrimeGrid.General.cutoff
#print PrimeGrid.General.price
#print PrimeGrid.General.drift
#print PrimeGrid.General.osc
#print PrimeGrid.General.fac
#print PrimeGrid.General.V
#print PrimeGrid.General.logTarget
#print PrimeGrid.General.slow
#print PrimeGrid.General.squareTerm
#print PrimeGrid.General.tailTerm
#print PrimeGrid.General.U
#print PrimeGrid.General.F
#print PrimeGrid.General.v
#print PrimeGrid.General.delta
#print PrimeGrid.General.lost
#print PrimeGrid.General.D
#print PrimeGrid.General.variation
#print PrimeGrid.General.X
#print PrimeGrid.General.M
#print PrimeGrid.General.Y
#print PrimeGrid.General.UP
#print PrimeGrid.General.FP
#print PrimeGrid.General.deltaP
#print PrimeGrid.General.ratio
#print PrimeGrid.General.DP
#print PrimeGrid.General.total
#print PrimeGrid.General.MP
#print PrimeGrid.General.Same
#print PrimeGrid.General.seen
#print PrimeGrid.General.primeHistory
#print PrimeGrid.General.realU
#print PrimeGrid.General.realF
#print PrimeGrid.General.realV
#print PrimeGrid.General.windowSup
#print PrimeGrid.General.supLoss
#print PrimeGrid.General.realSupLoss
#print PrimeGrid.General.Dstar
#print PrimeGrid.General.absDrift
#print PrimeGrid.General.martMax
#print PrimeGrid.General.Ready
#print PrimeGrid.General.Good
#print PrimeGrid.General.C

-- General-radius signatures, including all implicit parameters.
#check @PrimeGrid.General.mem_cell
#check @PrimeGrid.General.mem_lattice
#check @PrimeGrid.General.mem_openLattice
#check @PrimeGrid.General.open_card
#check @PrimeGrid.General.g_mean
#check @PrimeGrid.General.g_values
#check @PrimeGrid.General.g_integer
#check @PrimeGrid.General.actual_eq
#check @PrimeGrid.General.strict_count
#check @PrimeGrid.General.periodic_discrepancy
#check @PrimeGrid.General.strip_error
#check @PrimeGrid.General.component_discrepancy
#check @PrimeGrid.General.integer_discrepancy
#check @PrimeGrid.General.exposed_boundary
#check @PrimeGrid.General.component_bound
#check @PrimeGrid.General.components_eq
#check @PrimeGrid.General.true_count
#check @PrimeGrid.General.topological_bound
#check @PrimeGrid.General.endpoint_separation
#check @PrimeGrid.General.grid_average
#check @PrimeGrid.General.cutoff_product
#check @PrimeGrid.General.exposed_conditional
#check @PrimeGrid.General.expected_components
#check @PrimeGrid.General.prime_expected_components
#check @PrimeGrid.General.expected_topological_count
#check @PrimeGrid.General.drift_integer
#check @PrimeGrid.General.small_drift
#check @PrimeGrid.General.condExp_hit
#check @PrimeGrid.General.condExp_F
#check @PrimeGrid.General.delta_meas
#check @PrimeGrid.General.condExp_variance
#check @PrimeGrid.General.conditional_M
#check @PrimeGrid.General.martingale
#check @PrimeGrid.General.square_integrable
#check @PrimeGrid.General.doob_L2
#check @PrimeGrid.General.mertens_uniform
#check @PrimeGrid.General.comparison
#check @PrimeGrid.General.ratio_comparison
#check @PrimeGrid.General.square_series
#check @PrimeGrid.General.slow_series
#check @PrimeGrid.General.drift_series
#check @PrimeGrid.General.good
#check @PrimeGrid.General.finite_maximal
#check @PrimeGrid.General.project_avg
#check @PrimeGrid.General.prime_condExp_hit
#check @PrimeGrid.General.prime_condExp_F
#check @PrimeGrid.General.prime_condExp_variance
#check @PrimeGrid.General.deltaP_predictable
#check @PrimeGrid.General.prime_martingale
#check @PrimeGrid.General.prime_memLp
#check @PrimeGrid.General.auxiliary_maximal
#check @PrimeGrid.General.Dstar_series
#check @PrimeGrid.General.total_drift_ae
#check @PrimeGrid.General.maximal_finite
#check @PrimeGrid.General.maximal_eventually
#check @PrimeGrid.General.prime_maximal
#check @PrimeGrid.General.subsequence_ae
#check @PrimeGrid.General.sandwich
#check @PrimeGrid.General.product_asymptotic
#check @PrimeGrid.General.log_asymptotic
#check @PrimeGrid.General.floor_sup
#check @PrimeGrid.General.real_maximal
#check @PrimeGrid.General.real_maximal_finite
#check @PrimeGrid.General.real_product_asymptotic
#check @PrimeGrid.General.real_log_asymptotic
#check @PrimeGrid.General.joint_asymptotics
#check @PrimeGrid.General.joint_limits
#check @PrimeGrid.General.half_compatibility
#check @PrimeGrid.General.mem_cell_interior
#check @PrimeGrid.General.exposed_iff
#check @PrimeGrid.General.survivor_frontier
#check @PrimeGrid.General.prime_frontier
#check @PrimeGrid.General.fixed_mass
#check @PrimeGrid.General.fixed_conditional
#check @PrimeGrid.General.exposure_probability

-- Transitive axioms of every named public declaration in the project.

-- PrimeGrid/Asymptotic.lean
#print axioms PrimeGrid.UniformTail
#print axioms PrimeGrid.uniform_mul
#print axioms PrimeGrid.uniform_ratio
#print axioms PrimeGrid.uniformNat_iff
#print axioms PrimeGrid.VP_log_uniform
#print axioms PrimeGrid.log_of_product
#print axioms PrimeGrid.log_asymptotic

-- PrimeGrid/Averaging.lean
#print axioms PrimeGrid.avg
#print axioms PrimeGrid.update_agree
#print axioms PrimeGrid.resample
#print axioms PrimeGrid.F_resampled
#print axioms PrimeGrid.mean_hit
#print axioms PrimeGrid.conditional_F
#print axioms PrimeGrid.centered_bound
#print axioms PrimeGrid.conditional_variance
#print axioms PrimeGrid.conditional_M
#print axioms PrimeGrid.test_avg
#print axioms PrimeGrid.M_test
#print axioms PrimeGrid.martingale
#print axioms PrimeGrid.expect_M
#print axioms PrimeGrid.expect_F
#print axioms PrimeGrid.integral_F

-- PrimeGrid/Cells.lean
#print axioms PrimeGrid.cell
#print axioms PrimeGrid.tail
#print axioms PrimeGrid.hit
#print axioms PrimeGrid.finite_unit
#print axioms PrimeGrid.measurable_cell
#print axioms PrimeGrid.hit_nonneg
#print axioms PrimeGrid.hit_le
#print axioms PrimeGrid.tail_vol
#print axioms PrimeGrid.tail_avoids
#print axioms PrimeGrid.sum_hit

-- PrimeGrid/Chebyshev.lean
#print axioms PrimeGrid.primes
#print axioms PrimeGrid.mem_primes
#print axioms PrimeGrid.P
#print axioms PrimeGrid.VP
#print axioms PrimeGrid.P_pos
#print axioms PrimeGrid.VP_pos
#print axioms PrimeGrid.VP_eq
#print axioms PrimeGrid.VP_le_one
#print axioms PrimeGrid.prime_sum_step
#print axioms PrimeGrid.weight
#print axioms PrimeGrid.W
#print axioms PrimeGrid.weight_tail
#print axioms PrimeGrid.W_bound
#print axioms PrimeGrid.log_factorial_sum
#print axioms PrimeGrid.cost
#print axioms PrimeGrid.S
#print axioms PrimeGrid.E
#print axioms PrimeGrid.B
#print axioms PrimeGrid.B_pos
#print axioms PrimeGrid.first_mertens

-- PrimeGrid/Dyadic.lean
#print axioms PrimeGrid.dyadic_top
#print axioms PrimeGrid.bad
#print axioms PrimeGrid.markov_dyadic
#print axioms PrimeGrid.dyadic_ae

-- PrimeGrid/Estimates.lean
#print axioms PrimeGrid.AP
#print axioms PrimeGrid.bP
#print axioms PrimeGrid.scale
#print axioms PrimeGrid.K
#print axioms PrimeGrid.C
#print axioms PrimeGrid.K_pos
#print axioms PrimeGrid.C_pos
#print axioms PrimeGrid.scale_pos
#print axioms PrimeGrid.bP_nonneg
#print axioms PrimeGrid.bP_le
#print axioms PrimeGrid.VP_ratio
#print axioms PrimeGrid.ratio_bound
#print axioms PrimeGrid.AP_bound
#print axioms PrimeGrid.arithmetic_bound
#print axioms PrimeGrid.scale_ge
#print axioms PrimeGrid.rhs_bound

-- PrimeGrid/General/Arithmetic.lean
#print axioms PrimeGrid.General.countConst
#print axioms PrimeGrid.General.countConst_pos
#print axioms PrimeGrid.General.countOK
#print axioms PrimeGrid.General.count_eventually
#print axioms PrimeGrid.General.growth
#print axioms PrimeGrid.General.growth_eq
#print axioms PrimeGrid.General.ratio_comparison
#print axioms PrimeGrid.General.labelWeight
#print axioms PrimeGrid.General.labelWeight_pos
#print axioms PrimeGrid.General.envelope_point
#print axioms PrimeGrid.General.driftConst
#print axioms PrimeGrid.General.driftConst_pos
#print axioms PrimeGrid.General.driftSum
#print axioms PrimeGrid.General.envelope_nonneg
#print axioms PrimeGrid.General.drift_sum_bound
#print axioms PrimeGrid.General.drift_series
#print axioms PrimeGrid.General.Good
#print axioms PrimeGrid.General.good
#print axioms PrimeGrid.General.Good.large

-- PrimeGrid/General/Asymptotic.lean
#print axioms PrimeGrid.General.subseq
#print axioms PrimeGrid.General.bad
#print axioms PrimeGrid.General.subseq_strict
#print axioms PrimeGrid.General.subseq_top
#print axioms PrimeGrid.General.log_subseq
#print axioms PrimeGrid.General.markov
#print axioms PrimeGrid.General.failure_series
#print axioms PrimeGrid.General.subsequence_ae
#print axioms PrimeGrid.General.block
#print axioms PrimeGrid.General.block_tendsto
#print axioms PrimeGrid.General.sandwich
#print axioms PrimeGrid.General.bracket
#print axioms PrimeGrid.General.interpolate
#print axioms PrimeGrid.General.product_asymptotic
#print axioms PrimeGrid.General.log_of_product
#print axioms PrimeGrid.General.log_asymptotic

-- PrimeGrid/General/Boundary.lean
#print axioms PrimeGrid.General.partition_bound
#print axioms PrimeGrid.General.deleted
#print axioms PrimeGrid.General.point
#print axioms PrimeGrid.General.Exposed
#print axioms PrimeGrid.General.marks
#print axioms PrimeGrid.General.ends
#print axioms PrimeGrid.General.deleted_closed
#print axioms PrimeGrid.General.endpoint_abs
#print axioms PrimeGrid.General.ends_deleted
#print axioms PrimeGrid.General.interior_hit
#print axioms PrimeGrid.General.exposed_boundary
#print axioms PrimeGrid.General.few_marks
#print axioms PrimeGrid.General.component_bound
#print axioms PrimeGrid.General.component_crude

-- PrimeGrid/General/Bounds.lean
#print axioms PrimeGrid.General.auxiliary_maximal
#print axioms PrimeGrid.General.prime_memLp
#print axioms PrimeGrid.General.total_drift_ae
#print axioms PrimeGrid.General.real_maximal_finite

-- PrimeGrid/General/Cells.lean
#print axioms PrimeGrid.General.cell
#print axioms PrimeGrid.General.hit
#print axioms PrimeGrid.General.choices
#print axioms PrimeGrid.General.strictChoices
#print axioms PrimeGrid.General.actual
#print axioms PrimeGrid.General.measurable_cell
#print axioms PrimeGrid.General.finite_hit
#print axioms PrimeGrid.General.mem_cell
#print axioms PrimeGrid.General.hit_bound
#print axioms PrimeGrid.General.actual_le
#print axioms PrimeGrid.General.actual_eq
#print axioms PrimeGrid.General.strict_count
#print axioms PrimeGrid.General.actual_sum
#print axioms PrimeGrid.General.measurable_actual
#print axioms PrimeGrid.General.actual_int
#print axioms PrimeGrid.General.sum_hit
#print axioms PrimeGrid.General.strips
#print axioms PrimeGrid.General.strips_bound
#print axioms PrimeGrid.General.off_strips
#print axioms PrimeGrid.General.actual_difference
#print axioms PrimeGrid.General.edge
#print axioms PrimeGrid.General.edge_pos
#print axioms PrimeGrid.General.strip_error

-- PrimeGrid/General/Components.lean
#print axioms PrimeGrid.General.prefixSet
#print axioms PrimeGrid.General.Ready
#print axioms PrimeGrid.General.ready
#print axioms PrimeGrid.General.ready_V_pos
#print axioms PrimeGrid.General.prefix_few
#print axioms PrimeGrid.General.measurable_prefix
#print axioms PrimeGrid.General.exposed_mean
#print axioms PrimeGrid.General.marks_mean
#print axioms PrimeGrid.General.labels
#print axioms PrimeGrid.General.labels_pos
#print axioms PrimeGrid.General.expected_components
#print axioms PrimeGrid.General.prefix_drift
#print axioms PrimeGrid.General.drift_integer
#print axioms PrimeGrid.General.envelope
#print axioms PrimeGrid.General.expected_drift

-- PrimeGrid/General/Conditional.lean
#print axioms PrimeGrid.General.lostP
#print axioms PrimeGrid.General.lost_prefix
#print axioms PrimeGrid.General.prime_location
#print axioms PrimeGrid.General.FP_integrable
#print axioms PrimeGrid.General.lost_integrable
#print axioms PrimeGrid.General.deltaP_integrable
#print axioms PrimeGrid.General.prime_condExp_hit
#print axioms PrimeGrid.General.prime_condExp_F
#print axioms PrimeGrid.General.primeCenter
#print axioms PrimeGrid.General.prime_centered
#print axioms PrimeGrid.General.prime_centered_integrable
#print axioms PrimeGrid.General.prime_condExp_variance
#print axioms PrimeGrid.General.prime_condExp_square_integrable
#print axioms PrimeGrid.General.prime_components_integrable
#print axioms PrimeGrid.General.prime_expected_components
#print axioms PrimeGrid.General.prime_drift_bound
#print axioms PrimeGrid.General.prime_drift_integer

-- PrimeGrid/General/Exposure.lean
#print axioms PrimeGrid.General.free
#print axioms PrimeGrid.General.survive
#print axioms PrimeGrid.General.avoid
#print axioms PrimeGrid.General.free_nonneg
#print axioms PrimeGrid.General.survive_update
#print axioms PrimeGrid.General.survive_mean
#print axioms PrimeGrid.General.avoid_eq
#print axioms PrimeGrid.General.after
#print axioms PrimeGrid.General.cutoff_ge
#print axioms PrimeGrid.General.avoid_le
#print axioms PrimeGrid.General.after_prod
#print axioms PrimeGrid.General.cutoff_product
#print axioms PrimeGrid.General.remaining_product
#print axioms PrimeGrid.General.values
#print axioms PrimeGrid.General.exposedFlag
#print axioms PrimeGrid.General.flag_update
#print axioms PrimeGrid.General.exposed_conditional

-- PrimeGrid/General/Finite.lean
#print axioms PrimeGrid.General.before
#print axioms PrimeGrid.General.v_prefix
#print axioms PrimeGrid.General.enum_large
#print axioms PrimeGrid.General.all_indices
#print axioms PrimeGrid.General.enum_sum
#print axioms PrimeGrid.General.variation_bound
#print axioms PrimeGrid.General.expect_F_le
#print axioms PrimeGrid.General.second_sum
#print axioms PrimeGrid.General.increment_bound
#print axioms PrimeGrid.General.varianceConst
#print axioms PrimeGrid.General.varianceConst_pos
#print axioms PrimeGrid.General.finite_second
#print axioms PrimeGrid.General.finite_doob
#print axioms PrimeGrid.General.mean_square
#print axioms PrimeGrid.General.maxError
#print axioms PrimeGrid.General.C
#print axioms PrimeGrid.General.C_pos
#print axioms PrimeGrid.General.finite_first
#print axioms PrimeGrid.General.maxError_le
#print axioms PrimeGrid.General.finite_maximal

-- PrimeGrid/General/Geometry.lean
#print axioms PrimeGrid.General.beta_integer
#print axioms PrimeGrid.General.beta_not_int
#print axioms PrimeGrid.General.intDist
#print axioms PrimeGrid.General.intDist_le_gap
#print axioms PrimeGrid.General.intDist_neg
#print axioms PrimeGrid.General.intDist_pos
#print axioms PrimeGrid.General.endpoint_separation
#print axioms PrimeGrid.General.integer_discrepancy
#print axioms PrimeGrid.General.UP_few
#print axioms PrimeGrid.General.true_count
#print axioms PrimeGrid.General.topological_bound
#print axioms PrimeGrid.General.expected_topological_count
#print axioms PrimeGrid.General.beta_one
#print axioms PrimeGrid.General.small_radius
#print axioms PrimeGrid.General.small_drift
#print axioms PrimeGrid.General.cell_half
#print axioms PrimeGrid.General.half_compatibility

-- PrimeGrid/General/Grid.lean
#print axioms PrimeGrid.General.gap
#print axioms PrimeGrid.General.gap_pos
#print axioms PrimeGrid.General.gap_le
#print axioms PrimeGrid.General.distEdge
#print axioms PrimeGrid.General.distEdge_pos
#print axioms PrimeGrid.General.grid_separation
#print axioms PrimeGrid.General.stepConst
#print axioms PrimeGrid.General.gridConst
#print axioms PrimeGrid.General.step_pos
#print axioms PrimeGrid.General.grid_pos
#print axioms PrimeGrid.General.grid_root_sum
#print axioms PrimeGrid.General.grid_rev
#print axioms PrimeGrid.General.cutoff
#print axioms PrimeGrid.General.price
#print axioms PrimeGrid.General.logConst
#print axioms PrimeGrid.General.logConst_pos
#print axioms PrimeGrid.General.price_nonneg
#print axioms PrimeGrid.General.price_le
#print axioms PrimeGrid.General.gridBudget
#print axioms PrimeGrid.General.gridBudget_pos
#print axioms PrimeGrid.General.grid_average

-- PrimeGrid/General/History.lean
#print axioms PrimeGrid.General.Same
#print axioms PrimeGrid.General.seen
#print axioms PrimeGrid.General.num_project
#print axioms PrimeGrid.General.same_iff
#print axioms PrimeGrid.General.seen_le
#print axioms PrimeGrid.General.primeHistory
#print axioms PrimeGrid.General.MP_adapted
#print axioms PrimeGrid.General.deltaP_predictable
#print axioms PrimeGrid.General.MP_test
#print axioms PrimeGrid.General.prime_martingale
#print axioms PrimeGrid.General.project_avg

-- PrimeGrid/General/Infinite.lean
#print axioms PrimeGrid.General.windowSup
#print axioms PrimeGrid.General.trunc
#print axioms PrimeGrid.General.Dstar
#print axioms PrimeGrid.General.martMax
#print axioms PrimeGrid.General.supLoss
#print axioms PrimeGrid.General.measurable_window
#print axioms PrimeGrid.General.measurable_trunc
#print axioms PrimeGrid.General.trunc_mono
#print axioms PrimeGrid.General.trunc_sup
#print axioms PrimeGrid.General.window_transfer
#print axioms PrimeGrid.General.total_nonneg
#print axioms PrimeGrid.General.total_mono
#print axioms PrimeGrid.General.DP_le
#print axioms PrimeGrid.General.Dstar_bound
#print axioms PrimeGrid.General.measurable_mart
#print axioms PrimeGrid.General.measurable_error
#print axioms PrimeGrid.General.martingale_maximal
#print axioms PrimeGrid.General.maximal_bound
#print axioms PrimeGrid.General.measurable_supLoss
#print axioms PrimeGrid.General.maximal_eventually
#print axioms PrimeGrid.General.absDrift
#print axioms PrimeGrid.General.Dstar_series
#print axioms PrimeGrid.General.integrable_max
#print axioms PrimeGrid.General.maximal_finite
#print axioms PrimeGrid.General.prime_maximal

-- PrimeGrid/General/Labels.lean
#print axioms PrimeGrid.General.mem_cell_interior
#print axioms PrimeGrid.General.exposed_iff
#print axioms PrimeGrid.General.survivor_frontier
#print axioms PrimeGrid.General.fixedDigit
#print axioms PrimeGrid.General.fixed_inter
#print axioms PrimeGrid.General.fixed_mass
#print axioms PrimeGrid.General.fixed_conditional
#print axioms PrimeGrid.General.exposure_probability
#print axioms PrimeGrid.General.prime_frontier

-- PrimeGrid/General/Lattice.lean
#print axioms PrimeGrid.General.k
#print axioms PrimeGrid.General.beta
#print axioms PrimeGrid.General.k_le
#print axioms PrimeGrid.General.beta_nonneg
#print axioms PrimeGrid.General.beta_lt
#print axioms PrimeGrid.General.lattice
#print axioms PrimeGrid.General.openLattice
#print axioms PrimeGrid.General.g
#print axioms PrimeGrid.General.h
#print axioms PrimeGrid.General.mem_lattice
#print axioms PrimeGrid.General.mem_openLattice
#print axioms PrimeGrid.General.open_card
#print axioms PrimeGrid.General.g_eq
#print axioms PrimeGrid.General.measurable_g
#print axioms PrimeGrid.General.periodic_g
#print axioms PrimeGrid.General.g_nonneg
#print axioms PrimeGrid.General.abs_h
#print axioms PrimeGrid.General.g_bound
#print axioms PrimeGrid.General.g_values
#print axioms PrimeGrid.General.h_ae
#print axioms PrimeGrid.General.h_ae_zero
#print axioms PrimeGrid.General.g_integer
#print axioms PrimeGrid.General.bounded_interval
#print axioms PrimeGrid.General.h_int
#print axioms PrimeGrid.General.h_mean
#print axioms PrimeGrid.General.g_mean
#print axioms PrimeGrid.General.osc
#print axioms PrimeGrid.General.osc_nonneg
#print axioms PrimeGrid.General.interval_bound
#print axioms PrimeGrid.General.periodic_discrepancy

-- PrimeGrid/General/Martingale.lean
#print axioms PrimeGrid.General.integral_actual_le
#print axioms PrimeGrid.General.conditional_variance
#print axioms PrimeGrid.General.condExp_centered_sq
#print axioms PrimeGrid.General.condExp_variance
#print axioms PrimeGrid.General.conditional_M
#print axioms PrimeGrid.General.M_test
#print axioms PrimeGrid.General.martingale
#print axioms PrimeGrid.General.expect_M
#print axioms PrimeGrid.General.square_integrable
#print axioms PrimeGrid.General.expect_F
#print axioms PrimeGrid.General.F_le_product
#print axioms PrimeGrid.General.Y_test
#print axioms PrimeGrid.General.doob_L2
#print axioms PrimeGrid.General.increment_variance
#print axioms PrimeGrid.General.second_step

-- PrimeGrid/General/Model.lean
#print axioms PrimeGrid.General.U
#print axioms PrimeGrid.General.F
#print axioms PrimeGrid.General.v
#print axioms PrimeGrid.General.delta
#print axioms PrimeGrid.General.lost
#print axioms PrimeGrid.General.D
#print axioms PrimeGrid.General.variation
#print axioms PrimeGrid.General.X
#print axioms PrimeGrid.General.M
#print axioms PrimeGrid.General.Y
#print axioms PrimeGrid.General.U_subset
#print axioms PrimeGrid.General.U_measurable
#print axioms PrimeGrid.General.U_finite
#print axioms PrimeGrid.General.v_pos
#print axioms PrimeGrid.General.v_step
#print axioms PrimeGrid.General.D_step
#print axioms PrimeGrid.General.F_zero
#print axioms PrimeGrid.General.M_zero
#print axioms PrimeGrid.General.Y_zero
#print axioms PrimeGrid.General.F_step
#print axioms PrimeGrid.General.U_known
#print axioms PrimeGrid.General.F_known
#print axioms PrimeGrid.General.delta_known
#print axioms PrimeGrid.General.delta_meas
#print axioms PrimeGrid.General.D_known
#print axioms PrimeGrid.General.D_predictable
#print axioms PrimeGrid.General.M_known
#print axioms PrimeGrid.General.Y_known
#print axioms PrimeGrid.General.M_frozen
#print axioms PrimeGrid.General.variation_mono
#print axioms PrimeGrid.General.D_bound
#print axioms PrimeGrid.General.lost_update
#print axioms PrimeGrid.General.F_update
#print axioms PrimeGrid.General.mean_hit
#print axioms PrimeGrid.General.condExp_hit
#print axioms PrimeGrid.General.conditional_F
#print axioms PrimeGrid.General.condExp_F

-- PrimeGrid/General/Pieces.lean
#print axioms PrimeGrid.General.Piece
#print axioms PrimeGrid.General.Pieces
#print axioms PrimeGrid.General.Few
#print axioms PrimeGrid.General.components
#print axioms PrimeGrid.General.Few.minimal
#print axioms PrimeGrid.General.Few.attained
#print axioms PrimeGrid.General.Piece.one
#print axioms PrimeGrid.General.few_empty
#print axioms PrimeGrid.General.Few.union
#print axioms PrimeGrid.General.Piece.meas
#print axioms PrimeGrid.General.Piece.error
#print axioms PrimeGrid.General.periodic_int
#print axioms PrimeGrid.General.Few.error
#print axioms PrimeGrid.General.g_int
#print axioms PrimeGrid.General.discrepancy
#print axioms PrimeGrid.General.drift
#print axioms PrimeGrid.General.drift_bound

-- PrimeGrid/General/PrimeModel.lean
#print axioms PrimeGrid.General.UP
#print axioms PrimeGrid.General.FP
#print axioms PrimeGrid.General.ratio
#print axioms PrimeGrid.General.deltaP
#print axioms PrimeGrid.General.DP
#print axioms PrimeGrid.General.total
#print axioms PrimeGrid.General.MP
#print axioms PrimeGrid.General.UP_finite
#print axioms PrimeGrid.General.UP_measurable
#print axioms PrimeGrid.General.FP_nonneg
#print axioms PrimeGrid.General.FP_mono
#print axioms PrimeGrid.General.FP_empty
#print axioms PrimeGrid.General.MP_empty
#print axioms PrimeGrid.General.U_prefix
#print axioms PrimeGrid.General.F_prefix
#print axioms PrimeGrid.General.X_prefix
#print axioms PrimeGrid.General.delta_prefix
#print axioms PrimeGrid.General.D_prefix
#print axioms PrimeGrid.General.M_prefix
#print axioms PrimeGrid.General.total_prefix
#print axioms PrimeGrid.General.full
#print axioms PrimeGrid.General.project_integrable
#print axioms PrimeGrid.General.project_integral
#print axioms PrimeGrid.General.FP_meas
#print axioms PrimeGrid.General.MP_meas
#print axioms PrimeGrid.General.total_meas
#print axioms PrimeGrid.General.MP_integrable
#print axioms PrimeGrid.General.MP_square_integrable
#print axioms PrimeGrid.General.total_integrable

-- PrimeGrid/General/Product.lean
#print axioms PrimeGrid.General.fac
#print axioms PrimeGrid.General.V
#print axioms PrimeGrid.General.logTarget
#print axioms PrimeGrid.General.fac_pos
#print axioms PrimeGrid.General.fac_half
#print axioms PrimeGrid.General.V_pos
#print axioms PrimeGrid.General.V_le_one
#print axioms PrimeGrid.General.V_empty
#print axioms PrimeGrid.General.prime_union
#print axioms PrimeGrid.General.prime_disjoint
#print axioms PrimeGrid.General.V_chain
#print axioms PrimeGrid.General.V_step
#print axioms PrimeGrid.General.log_fac_error
#print axioms PrimeGrid.General.logCost
#print axioms PrimeGrid.General.logCost_nonneg
#print axioms PrimeGrid.General.log_relative_error
#print axioms PrimeGrid.General.inverse_square_bound
#print axioms PrimeGrid.General.log_comparison
#print axioms PrimeGrid.General.scale_top
#print axioms PrimeGrid.General.correction_uniform
#print axioms PrimeGrid.General.uniform_power
#print axioms PrimeGrid.General.mertens_uniform
#print axioms PrimeGrid.General.logTarget_pos
#print axioms PrimeGrid.General.Comparison
#print axioms PrimeGrid.General.comparison
#print axioms PrimeGrid.General.inv_V_bound
#print axioms PrimeGrid.General.V_anti
#print axioms PrimeGrid.General.V_mono

-- PrimeGrid/General/RealCutoffs.lean
#print axioms PrimeGrid.General.realU
#print axioms PrimeGrid.General.realF
#print axioms PrimeGrid.General.realV
#print axioms PrimeGrid.General.realU_finite
#print axioms PrimeGrid.General.realV_pos
#print axioms PrimeGrid.General.floor_U
#print axioms PrimeGrid.General.floor_F
#print axioms PrimeGrid.General.floor_V
#print axioms PrimeGrid.General.realSupLoss
#print axioms PrimeGrid.General.floor_sup
#print axioms PrimeGrid.General.realSup_meas
#print axioms PrimeGrid.General.real_maximal
#print axioms PrimeGrid.General.real_product_of_nat
#print axioms PrimeGrid.General.real_log_of_nat
#print axioms PrimeGrid.General.real_product_asymptotic
#print axioms PrimeGrid.General.real_log_asymptotic
#print axioms PrimeGrid.General.joint_asymptotics
#print axioms PrimeGrid.General.uniform_limit
#print axioms PrimeGrid.General.uniformReal_tail
#print axioms PrimeGrid.General.joint_limits

-- PrimeGrid/General/Slow.lean
#print axioms PrimeGrid.General.slow
#print axioms PrimeGrid.General.damp
#print axioms PrimeGrid.General.remaining
#print axioms PrimeGrid.General.slowConst
#print axioms PrimeGrid.General.power_difference
#print axioms PrimeGrid.General.slow_le_cost
#print axioms PrimeGrid.General.slowSum
#print axioms PrimeGrid.General.remaining_nonneg
#print axioms PrimeGrid.General.slow_tail
#print axioms PrimeGrid.General.remaining_bound
#print axioms PrimeGrid.General.slow_bound
#print axioms PrimeGrid.General.slow_series

-- PrimeGrid/General/Square.lean
#print axioms PrimeGrid.General.squareTerm
#print axioms PrimeGrid.General.squareSum
#print axioms PrimeGrid.General.square_nonneg
#print axioms PrimeGrid.General.block_limit
#print axioms PrimeGrid.General.doubling
#print axioms PrimeGrid.General.squareConst
#print axioms PrimeGrid.General.squareConst_pos
#print axioms PrimeGrid.General.square_bound
#print axioms PrimeGrid.General.tailTerm
#print axioms PrimeGrid.General.prime_series
#print axioms PrimeGrid.General.square_series

-- PrimeGrid/General/Topology.lean
#print axioms PrimeGrid.General.family
#print axioms PrimeGrid.General.Piece.preconnected
#print axioms PrimeGrid.General.piece_of_connected
#print axioms PrimeGrid.General.families_le
#print axioms PrimeGrid.General.family_union
#print axioms PrimeGrid.General.family_pieces
#print axioms PrimeGrid.General.components_eq
#print axioms PrimeGrid.General.component_discrepancy

-- PrimeGrid/Infinite.lean
#print axioms PrimeGrid.ratio
#print axioms PrimeGrid.loss
#print axioms PrimeGrid.supLoss
#print axioms PrimeGrid.partialLoss
#print axioms PrimeGrid.measurable_loss
#print axioms PrimeGrid.measurable_supLoss
#print axioms PrimeGrid.measurable_partial
#print axioms PrimeGrid.partial_mono
#print axioms PrimeGrid.partial_sup
#print axioms PrimeGrid.maxErr_nn
#print axioms PrimeGrid.partial_le
#print axioms PrimeGrid.partial_expect
#print axioms PrimeGrid.maximal_eventually
#print axioms PrimeGrid.prime_maximal
#print axioms PrimeGrid.maximal_finite

-- PrimeGrid/Interpolation.lean
#print axioms PrimeGrid.VP_chain
#print axioms PrimeGrid.VP_mono
#print axioms PrimeGrid.VP_anti
#print axioms PrimeGrid.sandwich
#print axioms PrimeGrid.block
#print axioms PrimeGrid.block_tendsto
#print axioms PrimeGrid.UniformNat
#print axioms PrimeGrid.interpolate
#print axioms PrimeGrid.product_asymptotic

-- PrimeGrid/Laws.lean
#print axioms PrimeGrid.finite_probability
#print axioms PrimeGrid.finite_uniform
#print axioms PrimeGrid.finite_independence
#print axioms PrimeGrid.initial
#print axioms PrimeGrid.F_integrable
#print axioms PrimeGrid.X_integrable
#print axioms PrimeGrid.M_memLp
#print axioms PrimeGrid.history_frozen
#print axioms PrimeGrid.known_avg
#print axioms PrimeGrid.condExp_eq_avg
#print axioms PrimeGrid.condExp_F
#print axioms PrimeGrid.condExp_centered_sq
#print axioms PrimeGrid.condExp_variance
#print axioms PrimeGrid.finite_maximal_pi
#print axioms PrimeGrid.empty_horizon

-- PrimeGrid/Maximal.lean
#print axioms PrimeGrid.le_peak
#print axioms PrimeGrid.peak_le
#print axioms PrimeGrid.peak_zero
#print axioms PrimeGrid.peak_step
#print axioms PrimeGrid.recordAbs
#print axioms PrimeGrid.record_known
#print axioms PrimeGrid.record_nonneg
#print axioms PrimeGrid.absMax
#print axioms PrimeGrid.absMax_nonneg
#print axioms PrimeGrid.doob_L2_of_test
#print axioms PrimeGrid.doob_L2
#print axioms PrimeGrid.maxErr_pointwise
#print axioms PrimeGrid.finite_maximal

-- PrimeGrid/Mertens.lean
#print axioms PrimeGrid.log_nat_pos
#print axioms PrimeGrid.log_nat_top
#print axioms PrimeGrid.L
#print axioms PrimeGrid.L_pos
#print axioms PrimeGrid.mertens

-- PrimeGrid/Model.lean
#print axioms PrimeGrid.Sample
#print axioms PrimeGrid.law
#print axioms PrimeGrid.digit
#print axioms PrimeGrid.past
#print axioms PrimeGrid.U
#print axioms PrimeGrid.F
#print axioms PrimeGrid.factor
#print axioms PrimeGrid.V
#print axioms PrimeGrid.b
#print axioms PrimeGrid.A
#print axioms PrimeGrid.M
#print axioms PrimeGrid.err
#print axioms PrimeGrid.peak
#print axioms PrimeGrid.maxErr
#print axioms PrimeGrid.sample_nonempty
#print axioms PrimeGrid.law_eq_pi
#print axioms PrimeGrid.integral_law
#print axioms PrimeGrid.mem_past
#print axioms PrimeGrid.past_zero
#print axioms PrimeGrid.past_all
#print axioms PrimeGrid.past_step
#print axioms PrimeGrid.past_mono
#print axioms PrimeGrid.factor_pos
#print axioms PrimeGrid.V_pos
#print axioms PrimeGrid.V_step
#print axioms PrimeGrid.b_step
#print axioms PrimeGrid.A_step
#print axioms PrimeGrid.b_mono
#print axioms PrimeGrid.b_nonneg
#print axioms PrimeGrid.U_subset
#print axioms PrimeGrid.U_measurable
#print axioms PrimeGrid.U_finite
#print axioms PrimeGrid.F_nonneg
#print axioms PrimeGrid.F_zero
#print axioms PrimeGrid.M_zero
#print axioms PrimeGrid.tail_subset
#print axioms PrimeGrid.F_step
#print axioms PrimeGrid.Agree
#print axioms PrimeGrid.Known
#print axioms PrimeGrid.U_known
#print axioms PrimeGrid.F_known
#print axioms PrimeGrid.M_known
#print axioms PrimeGrid.history
#print axioms PrimeGrid.Agree.mono
#print axioms PrimeGrid.filtration
#print axioms PrimeGrid.Known.meas
#print axioms PrimeGrid.F_meas
#print axioms PrimeGrid.X
#print axioms PrimeGrid.corrected
#print axioms PrimeGrid.X_meas
#print axioms PrimeGrid.M_square_integrable
#print axioms PrimeGrid.maxErr_integrable
#print axioms PrimeGrid.frozen

-- PrimeGrid/Moments.lean
#print axioms PrimeGrid.orthogonal
#print axioms PrimeGrid.second_sum
#print axioms PrimeGrid.second_chain
#print axioms PrimeGrid.second_moment

-- PrimeGrid/PrimeModel.lean
#print axioms PrimeGrid.Ω
#print axioms PrimeGrid.marginal
#print axioms PrimeGrid.marginal_prob
#print axioms PrimeGrid.μ
#print axioms PrimeGrid.prime_probability
#print axioms PrimeGrid.uniform_digit
#print axioms PrimeGrid.independent_digits
#print axioms PrimeGrid.projection_law
#print axioms PrimeGrid.numerator
#print axioms PrimeGrid.UP
#print axioms PrimeGrid.FP
#print axioms PrimeGrid.UP_finite
#print axioms PrimeGrid.UP_measurable
#print axioms PrimeGrid.FP_mono
#print axioms PrimeGrid.FP_nonneg
#print axioms PrimeGrid.FP_le_one
#print axioms PrimeGrid.primes_empty
#print axioms PrimeGrid.FP_empty
#print axioms PrimeGrid.VP_empty
#print axioms PrimeGrid.len
#print axioms PrimeGrid.enum
#print axioms PrimeGrid.enum_mem
#print axioms PrimeGrid.enum_ge
#print axioms PrimeGrid.idx
#print axioms PrimeGrid.project
#print axioms PrimeGrid.project_meas
#print axioms PrimeGrid.project_law
#print axioms PrimeGrid.enum_surj
#print axioms PrimeGrid.image_past
#print axioms PrimeGrid.prefix_exists
#print axioms PrimeGrid.V_prefix
#print axioms PrimeGrid.U_prefix
#print axioms PrimeGrid.F_prefix
#print axioms PrimeGrid.FP_meas
#print axioms PrimeGrid.A_project
#print axioms PrimeGrid.b_project

-- PrimeGrid/RealCutoffs.lean
#print axioms PrimeGrid.realPrimes
#print axioms PrimeGrid.mem_realPrimes
#print axioms PrimeGrid.realU
#print axioms PrimeGrid.realF
#print axioms PrimeGrid.realV
#print axioms PrimeGrid.realU_finite
#print axioms PrimeGrid.realV_pos
#print axioms PrimeGrid.floor_primes
#print axioms PrimeGrid.floor_U
#print axioms PrimeGrid.floor_F
#print axioms PrimeGrid.floor_V
#print axioms PrimeGrid.floor_ge_two
#print axioms PrimeGrid.twice_floor
#print axioms PrimeGrid.log_floor_bound
#print axioms PrimeGrid.logCorrection
#print axioms PrimeGrid.log_floor_limit
#print axioms PrimeGrid.log_floor_uniform
#print axioms PrimeGrid.UniformReal
#print axioms PrimeGrid.floor_transfer
#print axioms PrimeGrid.real_product_of_nat
#print axioms PrimeGrid.real_log_of_nat
#print axioms PrimeGrid.real_product_asymptotic
#print axioms PrimeGrid.real_log_asymptotic
#print axioms PrimeGrid.realSupLoss
#print axioms PrimeGrid.floor_sup
#print axioms PrimeGrid.realSup_meas
#print axioms PrimeGrid.scale_floor
#print axioms PrimeGrid.real_maximal
#print axioms PrimeGrid.joint_asymptotics

-- PrimeGrid/Variance.lean
#print axioms PrimeGrid.D
#print axioms PrimeGrid.D_zero
#print axioms PrimeGrid.D_known
#print axioms PrimeGrid.D_test
#print axioms PrimeGrid.delta_bound
#print axioms PrimeGrid.second_step
