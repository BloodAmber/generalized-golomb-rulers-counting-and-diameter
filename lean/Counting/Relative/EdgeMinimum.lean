import Counting.Relative.EdgeLower

noncomputable section
namespace RulerInterval.Relative.Fine
open Real Filter LMTransfer LMScale Greedy

/-- An arithmetic test for the span cutoff in the adaptive search. -/
theorem edge_minimum {K t m : ℕ} (ht : t ≤ K) (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hm : m = K*(K+1)/2+t) :
    firstSpan (m+1) = greedySum lmCap (K+1) t + (K+2) := by
  apply le_antisymm _ (first_lower hm)
  by_contra! h
  have hz := edge_padding hm (le_refl _)
  have hzero := (firstSpan_spec (m+1)).2 _ h
  rw [hzero] at hz
  have hp := (spacious_entropy ht (z:=0) (by omega) hk hl).1
  simp at hp

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.edge_minimum
