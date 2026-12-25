import Counting.Complements.BandRows

namespace ComplementPairs.Stage
open Finset

lemma row_low {T j k : ℕ} (hj : 0 < j) (hlt : j < T/2) (hne : j ≠ k) (w : List ℕ) :
    row T w j k = edges j (T+k-j) w + edges (T+k-j) j w := by
  unfold row
  rw [if_neg hne, zero_add]
  have hsub : ({j, T+k-j} : Finset ℕ) ⊆ Ico 1 (T+k) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rw [mem_Ico]
    omega
  rw [← sum_subset hsub]
  · rw [sum_pair (by omega)]
    have h1 : rowIndex T j (T+k-j) = j := by unfold rowIndex; omega
    have h2 : rowIndex T (T+k-j) (T+k-(T+k-j)) = j := by unfold rowIndex; omega
    have h3 : T+k-(T+k-j) = j := by omega
    rw [if_pos h1, if_pos h2, h3]
  · intro a ha hna
    rw [mem_Ico] at ha
    simp only [mem_insert, mem_singleton, not_or] at hna
    exact if_neg (by unfold rowIndex; omega)

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.row_low
