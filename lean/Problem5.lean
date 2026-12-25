import Counting.Relative.FirstSpanOrbits
import Counting.Relative.WeightedTotal
import Counting.Relative.MirrorEquivalent
import Counting.Relative.ShorterOptimal
import Counting.Relative.JointAggregate
import Counting.Relative.JointDifference
import Counting.Interval.IntervalRemainder

-- Exact counting by sparse inclusion-exclusion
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

-- Exact counts and bounded diameter search
#check LMTransfer.interval_count
#print axioms LMTransfer.interval_count
#check RulerInterval.Relative.interval_by_span
#print axioms RulerInterval.Relative.interval_by_span
#check RulerInterval.Relative.truncated_by_span
#print axioms RulerInterval.Relative.truncated_by_span
#check RulerInterval.Relative.exact_span
#print axioms RulerInterval.Relative.exact_span
#check LMTransfer.firstSpan_least
#print axioms LMTransfer.firstSpan_least
#check LMTransfer.firstSpan_step
#print axioms LMTransfer.firstSpan_step
#check LMTransfer.exact_minimum
#print axioms LMTransfer.exact_minimum
#check RulerInterval.Relative.exact_all_minimum
#print axioms RulerInterval.Relative.exact_all_minimum
#check LMTransfer.greedy_count
#print axioms LMTransfer.greedy_count

-- Logarithmic estimates
#check RulerInterval.linear_count
#print axioms RulerInterval.linear_count
#check RulerInterval.log_remainder
#print axioms RulerInterval.log_remainder
#check Marks.optimal_ruler_count
#print axioms Marks.optimal_ruler_count

-- Relative errors and state bounds
#check RulerInterval.Relative.shorter_interval
#print axioms RulerInterval.Relative.shorter_interval
#check RulerInterval.Relative.shorter_optimal
#print axioms RulerInterval.Relative.shorter_optimal
#check RulerInterval.Relative.shorter_span
#print axioms RulerInterval.Relative.shorter_span
#check RulerInterval.Relative.horizon_budget
#print axioms RulerInterval.Relative.horizon_budget
#check RulerInterval.Relative.depth_budget
#print axioms RulerInterval.Relative.depth_budget
#check RulerInterval.Relative.horizon_subexponential
#print axioms RulerInterval.Relative.horizon_subexponential
#check RulerInterval.Relative.subexponential
#print axioms RulerInterval.Relative.subexponential

-- Arbitrary spans and fixed points of reflection
#check RulerInterval.Relative.second_difference
#print axioms RulerInterval.Relative.second_difference
#check RulerInterval.Relative.reflection_difference
#print axioms RulerInterval.Relative.reflection_difference
#check RulerInterval.Relative.uniform_span
#print axioms RulerInterval.Relative.uniform_span
#check RulerInterval.Relative.mirror_count
#print axioms RulerInterval.Relative.mirror_count
#check RulerInterval.Relative.mirror_fraction
#print axioms RulerInterval.Relative.mirror_fraction

-- Relative enumeration of the reflection-fixed family
#check RulerInterval.Relative.failed_half
#print axioms RulerInterval.Relative.failed_half
#check RulerInterval.Relative.mirror_surplus
#print axioms RulerInterval.Relative.mirror_surplus
#check RulerInterval.Relative.dp_congr
#print axioms RulerInterval.Relative.dp_congr
#check RulerInterval.Relative.table_eq
#print axioms RulerInterval.Relative.table_eq
#check RulerInterval.Relative.table_rate
#print axioms RulerInterval.Relative.table_rate
#check RulerInterval.Relative.table_limit
#print axioms RulerInterval.Relative.table_limit
#check RulerInterval.Relative.mirror_budget
#print axioms RulerInterval.Relative.mirror_budget
