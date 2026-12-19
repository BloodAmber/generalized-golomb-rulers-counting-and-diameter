import Counting.Relative.SpanDifference
import Counting.Relative.Transfer

namespace RulerInterval.Relative
open Finset LMTransfer

/-- Translate a normalized word of span S inside [0,n). -/
lemma placement_sum (n S v : ℕ) :
    (∑ a ∈ range n, if a+S < n then v else 0) = (n-S)*v := by
  have h : (range n).filter (fun a => a+S < n) = range (n-S) := by
    ext a
    simp only [mem_filter,mem_range]
    omega
  rw [← sum_filter,h,sum_const,card_range,smul_eq_mul]

theorem interval_by_span (n : ℕ) :
    intervals n = 1 + ∑ S ∈ range n, (n-S)*directed S := by
  rw [intervals_eq,sum_comm]
  simp only [placement_sum]

theorem truncated_by_span (H n : ℕ) :
    total H n = 1 + ∑ r ∈ range n, ∑ S ∈ range n, (n-S)*short H r S := by
  rw [total,sum_comm]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  simp only [placement_sum]

theorem exact_span (S : ℕ) :
    (atSpan S).Finite ∧ 2*(atSpan S).ncard = directed S + symmetric S := by
  obtain ⟨hf,he⟩ := orbits_bounded (m:=S) (S:=S) fun hg => layer_le hg
  exact ⟨hf,by rw [he,exact_all,sum_add_distrib]; rfl⟩

end RulerInterval.Relative
#print axioms RulerInterval.Relative.interval_by_span
#print axioms RulerInterval.Relative.truncated_by_span
#print axioms RulerInterval.Relative.exact_span
