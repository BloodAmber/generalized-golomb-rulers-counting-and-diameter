import Counting.Complements.RunAdjacent
import Counting.Complements.RunJoin
import Counting.Complements.PieceSeparation
import Counting.Complements.SignedRecursive
import Counting.Complements.SignedPolynomial
import Counting.Complements.SignedOptimal
import Counting.Relative.JointAggregate
import Counting.Relative.JointDifference
import Counting.Complements.SignedBlank
import Counting.Complements.FrontPGF
import Counting.Complements.MaskExample
import Counting.Complements.MaskBlocks
import Counting.Complements.BandLaw
import Counting.Complements.BandColors
import Counting.Complements.BandShort
import Counting.Complements.MatchThreeError
import Counting.Complements.BandPolynomial
import Counting.Complements.BandSharp
import Counting.Complements.StableBernoulli
import Counting.Complements.StableNext
import Counting.Complements.StableRejection
import Counting.Complements.StableVariance
import Counting.Complements.SteinLimit
import Counting.Relative.BlockRatios
import Counting.Relative.EdgeTest
import Counting.Relative.EdgeMaximum
import Counting.Relative.FineSharedRatio
import Counting.Relative.MirrorCount
import Counting.Relative.ShorterOptimal
import Counting.Exact.ShortWitness
import Diameter.SmallExponent.ShiftSecond
import Diameter.Linear.ArbitraryTail
import Diameter.SmallExponent.CellLinearError
import Diameter.SmallExponent.CellRulers
import Diameter.Grid.CellStability
import Diameter.SmallExponent.CellStrict
import Diameter.Linear.ConditionalLong
import Counting.Interval.IntervalRemainder
import Probability.Windows.NonnegativeTest
import Probability.Circuits.PartitionLaw
import Probability.Windows.PastLimit
import Probability.Circuits.Peak
import Probability.Windows.RulerProbability
import Diameter.Rejection.SharpRejection
import Foundations.ShortMass
import Diameter.SublinearBounds.SublinearAsymptotic
import Probability.Windows.WindowTransition

/- Each import is a terminal module in the local dependency graph. The
declarations below expose the hypotheses at the main proof boundaries. -/

-- Minimum diameter and counting
#check RulerInterval.linear_count
#print axioms RulerInterval.linear_count
#print axioms RulerInterval.log_remainder
#check Marks.optimal_ruler_count
#print axioms Marks.optimal_ruler_count
#print axioms LMGraph.Partition.uniform_error
#check Superlinear.diameter_formula
#print axioms Superlinear.diameter_formula
#check Superlinear.relative_enumeration
#print axioms Superlinear.relative_enumeration
#print axioms Sharpness.sharp_rejection
#print axioms Sharpness.sharp_rejection_joint

-- Window laws and concentration
#print axioms RulerInterval.gap_probability
#print axioms RulerInterval.window_probability
#print axioms RulerInterval.growing_interval
#check Marks.uniform_ruler_windows
#print axioms Marks.uniform_ruler_windows
#print axioms Marks.distant_past_windows
#print axioms Marks.exponential_windows
#print axioms RulerInterval.Pairs.poisson_tv
#print axioms RulerInterval.Pairs.pair_full_tv
#check RulerInterval.all_lengths_tv
#print axioms RulerInterval.all_lengths_tv

-- The sublinear regime
#print axioms Sublinear.diameter_asymptotic
#check RulerGrid.diameter_formula
#print axioms RulerGrid.diameter_formula
#print axioms RulerGrid.finite_values
#check RulerGrid.precision
#print axioms RulerGrid.precision
#print axioms RulerGrid.arbitrary_precision
#print axioms RulerGrid.log_modulus
#print axioms RulerGrid.zero_limit
#print axioms RulerGrid.strict_upper
#check RulerGrid.small_exponent_rulers
#print axioms RulerGrid.small_exponent_rulers
#check RulerGrid.first_order
#print axioms RulerGrid.first_order
#check RulerGrid.linear_error
#print axioms RulerGrid.linear_error
#check RulerGrid.shift_lower
#print axioms RulerGrid.shift_lower
#check RulerGrid.remainder_lower
#print axioms RulerGrid.remainder_lower
#check RulerGrid.half_lower
#print axioms RulerGrid.half_lower

-- Exact finite counting
#check LMTransfer.interval_count
#print axioms LMTransfer.interval_count
#check LMTransfer.optimal_count
#print axioms LMTransfer.optimal_count
#check LMTransfer.witness
#print axioms LMTransfer.witness
#check LMTransfer.greedy_count
#print axioms LMTransfer.greedy_count

-- Relative enumeration with a truncated recurrence
#check RulerInterval.Relative.interval_equivalent
#print axioms RulerInterval.Relative.interval_equivalent
#check RulerInterval.Relative.optimal_equivalent
#print axioms RulerInterval.Relative.optimal_equivalent
#check RulerInterval.Relative.interval_rate
#print axioms RulerInterval.Relative.interval_rate
#check RulerInterval.Relative.optimal_rate
#print axioms RulerInterval.Relative.optimal_rate
#check RulerInterval.Relative.budget_rate
#print axioms RulerInterval.Relative.budget_rate
#check RulerInterval.Relative.all_sizes_eq
#print axioms RulerInterval.Relative.all_sizes_eq
#check RulerInterval.Relative.any_size_rate
#print axioms RulerInterval.Relative.any_size_rate
#check RulerInterval.Relative.shorter_optimal
#print axioms RulerInterval.Relative.shorter_optimal
#check RulerInterval.Relative.shorter_limit
#print axioms RulerInterval.Relative.shorter_limit
#check RulerInterval.Relative.depth_budget
#print axioms RulerInterval.Relative.depth_budget
#check RulerInterval.Relative.subexponential
#print axioms RulerInterval.Relative.subexponential
#check RulerInterval.Relative.shorter_interval
#print axioms RulerInterval.Relative.shorter_interval
#check RulerInterval.Relative.interval_limit
#print axioms RulerInterval.Relative.interval_limit
#check RulerInterval.Relative.shorter_span
#print axioms RulerInterval.Relative.shorter_span
#check RulerInterval.Relative.span_limit
#print axioms RulerInterval.Relative.span_limit
#check RulerInterval.Relative.reflection_difference
#print axioms RulerInterval.Relative.reflection_difference
#check RulerInterval.Relative.uniform_span
#print axioms RulerInterval.Relative.uniform_span
#check RulerInterval.Relative.mirror_count
#print axioms RulerInterval.Relative.mirror_count
#check RulerInterval.Relative.mirror_fraction
#print axioms RulerInterval.Relative.mirror_fraction
#check RulerInterval.Relative.horizon_budget
#print axioms RulerInterval.Relative.horizon_budget
#check RulerInterval.Relative.horizon_subexponential
#print axioms RulerInterval.Relative.horizon_subexponential

#check RulerInterval.Relative.Fine.edge_minimum
#print axioms RulerInterval.Relative.Fine.edge_minimum

#check RulerInterval.Relative.Fine.all_span_lower
#print axioms RulerInterval.Relative.Fine.all_span_lower

#check RulerInterval.Relative.Fine.uniform_feasible
#print axioms RulerInterval.Relative.Fine.uniform_feasible

#check RulerInterval.Relative.Fine.tilt_ratio
#print axioms RulerInterval.Relative.Fine.tilt_ratio

#check RulerInterval.Relative.Fine.shared_ratio
#print axioms RulerInterval.Relative.Fine.shared_ratio

#check RulerInterval.Relative.Fine.greedy_test
#print axioms RulerInterval.Relative.Fine.greedy_test

#check RunContacts.adjacent_rank
#print axioms RunContacts.adjacent_rank
#check Orientation.profile_rank
#print axioms Orientation.profile_rank
#check ComplementPairs.Stage.cut_degree
#print axioms ComplementPairs.Stage.cut_degree
#check Pieces.word_total
#print axioms Pieces.word_total
#check Pieces.Config.expectation
#print axioms Pieces.Config.expectation
#check Pieces.row_rank
#print axioms Pieces.row_rank
#check RunContacts.normalized
#print axioms RunContacts.normalized
#check Pieces.row_degree
#print axioms Pieces.row_degree
#check Pieces.strict_separation
#print axioms Pieces.strict_separation
#check SignedCover.weighted
#print axioms SignedCover.weighted
#check SignedCover.repeated
#print axioms SignedCover.repeated
#check SignedCover.row_step
#print axioms SignedCover.row_step
#check SignedCover.column_step
#print axioms SignedCover.column_step
#check SignedCover.reorder
#print axioms SignedCover.reorder
#check SignedCover.order_sum
#print axioms SignedCover.order_sum
#check SignedCover.word_count
#print axioms SignedCover.word_count
#check SignedCover.block_factor
#print axioms SignedCover.block_factor
#check SignedCover.contracted
#print axioms SignedCover.contracted
#check SignedCover.local_histogram
#print axioms SignedCover.local_histogram
#check SignedCover.graph_histogram
#print axioms SignedCover.graph_histogram
#check SignedCover.blank_factor
#print axioms SignedCover.blank_factor
#check SignedCover.capped_graph
#print axioms SignedCover.capped_graph
#check SignedCover.grouped_step
#print axioms SignedCover.grouped_step
#check SignedCover.two_ports
#print axioms SignedCover.two_ports
#check SignedCover.loopless
#print axioms SignedCover.loopless
#check SignedCover.Future.compress
#print axioms SignedCover.Future.compress
#check SignedCover.Future.aggregate_eq
#print axioms SignedCover.Future.aggregate_eq
#check SignedCover.Future.recursive_sweep
#print axioms SignedCover.Future.recursive_sweep
#check SignedCover.matrix_runs
#print axioms SignedCover.matrix_runs
#check SignedCover.run_histogram
#print axioms SignedCover.run_histogram
#check SignedCover.Window.histogram
#print axioms SignedCover.Window.histogram
#check SignedCover.Window.estimate_eq
#print axioms SignedCover.Window.estimate_eq
#check SignedCover.Window.estimate_limit
#print axioms SignedCover.Window.estimate_limit
#check RulerInterval.Relative.Joint.test_shift
#print axioms RulerInterval.Relative.Joint.test_shift
#check RulerInterval.Relative.Joint.difference_test
#print axioms RulerInterval.Relative.Joint.difference_test
#check RulerInterval.Relative.Joint.screened_profile
#print axioms RulerInterval.Relative.Joint.screened_profile
#check RulerInterval.Relative.Joint.interval_exact
#print axioms RulerInterval.Relative.Joint.interval_exact
#check RulerInterval.Relative.Joint.exact_span
#print axioms RulerInterval.Relative.Joint.exact_span
#check RulerInterval.Relative.Joint.classes_exact
#print axioms RulerInterval.Relative.Joint.classes_exact
#check RulerInterval.Relative.Joint.all_eq
#print axioms RulerInterval.Relative.Joint.all_eq
#check RulerInterval.Relative.Joint.mirror_cache
#print axioms RulerInterval.Relative.Joint.mirror_cache
#check RulerInterval.Relative.Joint.order_bound
#print axioms RulerInterval.Relative.Joint.order_bound
#check RulerInterval.Relative.Joint.reach_live
#print axioms RulerInterval.Relative.Joint.reach_live
#check RulerInterval.Relative.Joint.span_states
#print axioms RulerInterval.Relative.Joint.span_states
#check RulerInterval.Relative.Joint.optimal_states
#print axioms RulerInterval.Relative.Joint.optimal_states
#check RulerInterval.Relative.Joint.cap_bound
#print axioms RulerInterval.Relative.Joint.cap_bound

#check RulerInterval.Relative.Joint.relative
#print axioms RulerInterval.Relative.Joint.relative
#check RulerInterval.Relative.Joint.total_eq
#print axioms RulerInterval.Relative.Joint.total_eq
#check RulerInterval.Relative.Joint.total_limit
#print axioms RulerInterval.Relative.Joint.total_limit
#check RulerInterval.Relative.Joint.budget_exp
#print axioms RulerInterval.Relative.Joint.budget_exp
#check RulerInterval.Relative.Joint.all_states
#print axioms RulerInterval.Relative.Joint.all_states
#check RulerInterval.Relative.Joint.total_error
#print axioms RulerInterval.Relative.Joint.total_error
#check SignedCover.Future.band_states
#print axioms SignedCover.Future.band_states
#check EarlyRank.test_rank
#check ComplementPairs.Stage.folded_rank
#print axioms EarlyRank.test_rank
#print axioms ComplementPairs.Stage.folded_rank
#check ComplementPairs.Stage.frontier_rank
#print axioms ComplementPairs.Stage.frontier_rank
#check ComplementPairs.Stage.row_transfer
#print axioms ComplementPairs.Stage.row_transfer
#check ComplementPairs.Stage.band_pgf
#print axioms ComplementPairs.Stage.band_pgf
#check Orientation.Example.determinant
#print axioms Orientation.Example.determinant
#check Orientation.inventory_det
#print axioms Orientation.inventory_det
#check Orientation.inventory_rank
#print axioms Orientation.inventory_rank
#check Orientation.joint_tests
#print axioms Orientation.joint_tests
#check Orientation.fixed_pair_rank
#print axioms Orientation.fixed_pair_rank
#check ComplementPairs.Stage.band_independent
#print axioms ComplementPairs.Stage.band_independent
#check ComplementPairs.Stage.row_sum
#print axioms ComplementPairs.Stage.row_sum
#check ComplementPairs.Stage.separated_rows
#print axioms ComplementPairs.Stage.separated_rows
#check ComplementPairs.Stage.Threshold.biased_separation
#print axioms ComplementPairs.Stage.Threshold.biased_separation
#check ComplementPairs.Stage.Threshold.biased_blocks
#print axioms ComplementPairs.Stage.Threshold.biased_blocks
#check ComplementPairs.Stage.Threshold.screened_identity
#print axioms ComplementPairs.Stage.Threshold.screened_identity
#check ComplementPairs.Stage.Threshold.acceptance_lower
#print axioms ComplementPairs.Stage.Threshold.acceptance_lower
#check ComplementPairs.Stage.Threshold.screened_bound
#print axioms ComplementPairs.Stage.Threshold.screened_bound
#check ComplementPairs.Stage.Threshold.eventually_regular
#print axioms ComplementPairs.Stage.Threshold.eventually_regular
#check ComplementPairs.Stage.Threshold.screened_blocks
#print axioms ComplementPairs.Stage.Threshold.screened_blocks
#check ComplementPairs.Stage.Threshold.color_bound
#print axioms ComplementPairs.Stage.Threshold.color_bound
#check ComplementPairs.Stage.Threshold.marked_partition
#print axioms ComplementPairs.Stage.Threshold.marked_partition
#check ComplementPairs.Stage.Threshold.screened_partition
#print axioms ComplementPairs.Stage.Threshold.screened_partition
#check LocalChain.Chain.contract
#print axioms LocalChain.Chain.contract
#check LocalChain.Chain.forget
#print axioms LocalChain.Chain.forget
#check LocalChain.Chain.window_prod
#print axioms LocalChain.Chain.window_prod
#check LocalChain.Chain.window_bound
#print axioms LocalChain.Chain.window_bound
#check LocalChain.Chain.window_limit
#print axioms LocalChain.Chain.window_limit
#check ComplementPairs.Stage.Threshold.BandData.whole
#print axioms ComplementPairs.Stage.Threshold.BandData.whole
#check ComplementPairs.Stage.Threshold.BandData.transform_bound
#print axioms ComplementPairs.Stage.Threshold.BandData.transform_bound
#check ComplementPairs.Stage.Threshold.BandData.transform_limit
#print axioms ComplementPairs.Stage.Threshold.BandData.transform_limit
#check ComplementPairs.Stage.Threshold.BandData.good_of_cost
#print axioms ComplementPairs.Stage.Threshold.BandData.good_of_cost
#check ComplementPairs.Stage.Threshold.BandData.short_bound
#print axioms ComplementPairs.Stage.Threshold.BandData.short_bound
#check ComplementPairs.Stage.Threshold.BandData.short_limit
#print axioms ComplementPairs.Stage.Threshold.BandData.short_limit
#check SlotMatch.exchange
#print axioms SlotMatch.exchange
#check SlotMatch.Board.score_mean
#print axioms SlotMatch.Board.score_mean
#check SlotMatch.Board.board_bound
#print axioms SlotMatch.Board.board_bound
#check SlotMatch.sum_bound
#print axioms SlotMatch.sum_bound
#check SlotMatch.sup_solution
#print axioms SlotMatch.sup_solution
#check SlotMatch.compare
#print axioms SlotMatch.compare
#check SlotMatch.cutoff
#print axioms SlotMatch.cutoff
#check SlotMatch.Flags.formulas
#print axioms SlotMatch.Flags.formulas
#check SlotMatch.relabel
#print axioms SlotMatch.relabel
#check SlotMatch.mixture
#print axioms SlotMatch.mixture
#check SlotMatch.local_compare
#print axioms SlotMatch.local_compare
#check SlotMatch.second_count
#print axioms SlotMatch.second_count
#check SlotMatch.second_if_resampled
#print axioms SlotMatch.second_if_resampled
#check SlotMatch.Cut.resampling
#print axioms SlotMatch.Cut.resampling
#check SlotMatch.Cut.second_screen
#print axioms SlotMatch.Cut.second_screen
#check SlotMatch.Cut.screened_dominance
#print axioms SlotMatch.Cut.screened_dominance
#check SlotMatch.Cut.population_dominance
#print axioms SlotMatch.Cut.population_dominance
#check SlotMatch.Cut.screened_hits
#print axioms SlotMatch.Cut.screened_hits
#check SlotMatch.Cut.record_product
#print axioms SlotMatch.Cut.record_product
#check SlotMatch.Cut.record_screen
#print axioms SlotMatch.Cut.record_screen
#check SlotMatch.Cut.middle_mean
#print axioms SlotMatch.Cut.middle_mean
#check SlotMatch.Cut.overlap_sum
#print axioms SlotMatch.Cut.overlap_sum
#check SlotMatch.Cut.crowd_sum
#print axioms SlotMatch.Cut.crowd_sum
#check SlotMatch.Cut.discrepancy_sum
#print axioms SlotMatch.Cut.discrepancy_sum
#check SlotMatch.Cut.reflected_half
#print axioms SlotMatch.Cut.reflected_half
#check SlotMatch.Cut.second_bound
#print axioms SlotMatch.Cut.second_bound
#check SlotMatch.Cut.second_limit
#print axioms SlotMatch.Cut.second_limit
#check SlotMatch.Cut.pass_ratio
#print axioms SlotMatch.Cut.pass_ratio
#check SlotMatch.Cut.two_relative
#print axioms SlotMatch.Cut.two_relative
#check SlotMatch.Cut.two_error
#print axioms SlotMatch.Cut.two_error
#check SlotMatch.Cut.joint_bound
#print axioms SlotMatch.Cut.joint_bound
#check SlotMatch.Cut.history_bound
#print axioms SlotMatch.Cut.history_bound
#check SlotMatch.Cut.history_limit
#print axioms SlotMatch.Cut.history_limit
#check SlotMatch.Cut.cross_bound
#print axioms SlotMatch.Cut.cross_bound
#check SlotMatch.Cut.multi_bound
#print axioms SlotMatch.Cut.multi_bound
#check SlotMatch.Cut.third_joint
#print axioms SlotMatch.Cut.third_joint
#check SlotMatch.Cut.third_pass
#print axioms SlotMatch.Cut.third_pass
#check SlotMatch.Cut.third_rectangle
#print axioms SlotMatch.Cut.third_rectangle
#check SlotMatch.Cut.watch_proj_edges
#print axioms SlotMatch.Cut.watch_proj_edges
#check SlotMatch.Cut.mixed_bound
#print axioms SlotMatch.Cut.mixed_bound
#check SlotMatch.Cut.close_bound
#print axioms SlotMatch.Cut.close_bound
#check SlotMatch.Cut.cross_log
#print axioms SlotMatch.Cut.cross_log
#check SlotMatch.Cut.third_joint_rate
#print axioms SlotMatch.Cut.third_joint_rate
#check SlotMatch.Cut.third_error_limit
#print axioms SlotMatch.Cut.third_error_limit
#check SlotMatch.Cut.third_joint_limit
#print axioms SlotMatch.Cut.third_joint_limit
#check SlotMatch.Cut.third_pass_limit
#print axioms SlotMatch.Cut.third_pass_limit
#check SlotMatch.Cut.third_edges
#print axioms SlotMatch.Cut.third_edges
#check SlotMatch.Cut.third_moving
#print axioms SlotMatch.Cut.third_moving
#check SlotMatch.Cut.third_decomposition
#print axioms SlotMatch.Cut.third_decomposition
#check SlotMatch.Cut.marginal_bound
#print axioms SlotMatch.Cut.marginal_bound
#check SlotMatch.Cut.product_bound
#print axioms SlotMatch.Cut.product_bound
#check SlotMatch.Cut.lead_estimates
#print axioms SlotMatch.Cut.lead_estimates
#check SlotMatch.Cut.lead_overlap_sum
#print axioms SlotMatch.Cut.lead_overlap_sum
#check SlotMatch.Cut.leftover_bound
#print axioms SlotMatch.Cut.leftover_bound
#check SlotMatch.Cut.other_log
#print axioms SlotMatch.Cut.other_log
#check SlotMatch.Cut.marginal_rate
#print axioms SlotMatch.Cut.marginal_rate
#check SlotMatch.Cut.third_limit
#print axioms SlotMatch.Cut.third_limit
#check SlotMatch.Cut.pass_both_limit
#print axioms SlotMatch.Cut.pass_both_limit
#check SlotMatch.Cut.product_rate
#print axioms SlotMatch.Cut.product_rate
#check SlotMatch.Cut.three_relative
#print axioms SlotMatch.Cut.three_relative
#check SlotMatch.Cut.three_error
#print axioms SlotMatch.Cut.three_error
#check ComplementPairs.Stage.boundary_covariance
#print axioms ComplementPairs.Stage.boundary_covariance
#check ComplementPairs.Stage.bidirectional
#print axioms ComplementPairs.Stage.bidirectional
#check ComplementPairs.Stage.evaluate
#print axioms ComplementPairs.Stage.evaluate
#check ComplementPairs.Stage.Stable.stable
#print axioms ComplementPairs.Stage.Stable.stable
#check ComplementPairs.Stage.Stable.word_eq
#print axioms ComplementPairs.Stage.Stable.word_eq
#check ComplementPairs.Stage.Stable.word_roots
#print axioms ComplementPairs.Stage.Stable.word_roots
#check ComplementPairs.Stage.Stable.bernoulli
#print axioms ComplementPairs.Stage.Stable.bernoulli
#check ComplementPairs.Stage.Stable.next_nonreal
#print axioms ComplementPairs.Stage.Stable.next_nonreal
#check ComplementPairs.Stage.Threshold.greedy_mean
#print axioms ComplementPairs.Stage.Threshold.greedy_mean
#check ComplementPairs.Stage.Threshold.estimate
#print axioms ComplementPairs.Stage.Threshold.estimate
#check ComplementPairs.Stage.Threshold.greedy_tail
#print axioms ComplementPairs.Stage.Threshold.greedy_tail
#check ComplementPairs.Stage.Threshold.shifted
#print axioms ComplementPairs.Stage.Threshold.shifted
#check ComplementPairs.Stage.Threshold.poisson_tail
#print axioms ComplementPairs.Stage.Threshold.poisson_tail
#check ComplementPairs.Stage.Threshold.ruler_loss
#print axioms ComplementPairs.Stage.Threshold.ruler_loss
#check ComplementPairs.Stage.Threshold.void_bound
#print axioms ComplementPairs.Stage.Threshold.void_bound
#check ComplementPairs.Stage.Threshold.ratio
#print axioms ComplementPairs.Stage.Threshold.ratio
#check ComplementPairs.Stage.Threshold.lower_coeff
#print axioms ComplementPairs.Stage.Threshold.lower_coeff
#check ComplementPairs.Stage.Threshold.residual
#print axioms ComplementPairs.Stage.Threshold.residual
#check ComplementPairs.Stage.Threshold.point_lower
#print axioms ComplementPairs.Stage.Threshold.point_lower
#check ComplementPairs.Stage.Threshold.matched
#print axioms ComplementPairs.Stage.Threshold.matched
#check ComplementPairs.Stage.Threshold.variance_budget
#print axioms ComplementPairs.Stage.Threshold.variance_budget
#check ComplementPairs.Stage.Threshold.first_relative
#print axioms ComplementPairs.Stage.Threshold.first_relative
#check ComplementPairs.Stage.Threshold.first_limit
#print axioms ComplementPairs.Stage.Threshold.first_limit
#check ComplementPairs.Stage.joint_rank_two
#print axioms ComplementPairs.Stage.joint_rank_two
#check ComplementPairs.Stage.distance_runs
#print axioms ComplementPairs.Stage.distance_runs
#check ComplementPairs.Stage.distance_product
#print axioms ComplementPairs.Stage.distance_product
#check RulerInterval.Relative.Fine.block_slope
#print axioms RulerInterval.Relative.Fine.block_slope
#check RulerInterval.Relative.Fine.wide_ratios
#print axioms RulerInterval.Relative.Fine.wide_ratios
#check RulerInterval.Relative.Fine.sparse_comparison
#print axioms RulerInterval.Relative.Fine.sparse_comparison
#check RulerInterval.Relative.Fine.sparse_uniform
#print axioms RulerInterval.Relative.Fine.sparse_uniform
#check RulerInterval.Relative.Fine.max_count
#print axioms RulerInterval.Relative.Fine.max_count

#check RulerInterval.Relative.Fine.max_fraction
#print axioms RulerInterval.Relative.Fine.max_fraction
