import Counting.Exact.FirstSpan
import Counting.Relative.SpanOrbits

namespace RulerInterval.Relative
open Greedy Marks LMTransfer Finset

/-- All sizes at the actual minimum span, including sizes below the greedy regime. -/
theorem exact_all_minimum (m : ℕ) :
    (atSpan (firstSpan m)).Finite ∧
    (atSpan (firstSpan m)).ncard =
      (∑ r ∈ range (m+1), (N r (firstSpan m) + fixed r (firstSpan m))) / 2 := by
  have mono : StrictMono firstSpan := strictMono_nat_of_lt_succ fun r => by
    have := firstSpan_step r
    omega
  have bound {r : ℕ} {g : List ℕ} (hg : g ∈ LMTransfer.layer r (firstSpan m)) : r ≤ m := by
    obtain ⟨hv,he⟩ := mem_layer.mp hg
    have h := (firstSpan_least r).2 (show diameter (marks g) ∈ diameter '' {A | admissible r A}
      from ⟨marks g,encode hv,rfl⟩)
    rw [diam hv.1,he] at h
    exact mono.le_iff_le.mp h
  obtain ⟨hf,he⟩ := orbits_bounded bound
  refine ⟨hf,?_⟩
  rw [he,← exact_all]
  omega

end RulerInterval.Relative
#print axioms RulerInterval.Relative.exact_all_minimum
