import Counting.Complements.JointLower

namespace ComplementPairs
open Finset Sharpness

lemma sum_pairs_le_hits {T : ℕ} {S : Finset ℕ} (hs : ∀ i ∈ S, 2*i<T) :
    ∀ w : List ℕ, ∑ i ∈ S, pairs T i w ≤ hits T w
  | [] => by simp [pairs,hits]
  | [_] => by simp [pairs,hits]
  | a::b::l => by
    simp only [pairs, hits, sum_add_distrib]
    refine Nat.add_le_add ?_ (sum_pairs_le_hits hs (b::l))
    by_cases ha : a ∈ S
    · rw [sum_eq_single_of_mem a ha (by
        intro i _ hi
        simp [Ne.symm hi])]
      simp [hs a ha]
    · rw [sum_eq_zero (by
        intro i hi
        simp [show a ≠ i by rintro rfl; contradiction])]
      exact Nat.zero_le _

theorem outcome_excess {T r m : ℕ} {S : Finset ℕ} (hs : ∀ i ∈ S, 2*i<T)
    (hm : m < S.card*r) {w : List ℕ} (hw : outcome T S (fun _ => r) w = true) :
    m < hits T w ∧ m < (Greedy.segSums w).count T := by
  simp only [outcome,decide_eq_true_eq] at hw
  have h := sum_pairs_le_hits hs w
  rw [sum_congr rfl hw, sum_const, smul_eq_mul] at h
  exact ⟨hm.trans_le h, hm.trans_le (h.trans (hits_le T w))⟩

end ComplementPairs
#print axioms ComplementPairs.outcome_excess
