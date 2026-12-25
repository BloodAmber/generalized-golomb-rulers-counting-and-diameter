import Counting.Relative.FineTrim

open Finset
namespace RulerInterval.Relative.Fine

theorem sparse_pick (A : Finset ℕ) {n a m : ℕ} (ha : 0 < a) (h : A.card < n / (2*a) * (m+1)) :
    ∃ t < n, t + 2*a ≤ n ∧ (A.filter fun x => t ≤ x ∧ x < t + 2*a).card ≤ m := by
  have hsum : ∑ q ∈ range (n / (2 * a)), (A.filter fun x => x / (2 * a) = q).card ≤ A.card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
    · intro q₁ _ q₂ _ hne
      exact disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hex : ∃ q ∈ range (n / (2 * a)), (A.filter fun x => x / (2 * a) = q).card ≤ m := by
    by_contra hall
    push_neg at hall
    have hge : n / (2 * a) * (m + 1) ≤ ∑ q ∈ range (n / (2 * a)), (A.filter fun x => x / (2 * a) = q).card := by
      calc n / (2 * a) * (m + 1)
          = ∑ _ ∈ range (n / (2 * a)), (m + 1) := by simp
        _ ≤ ∑ q ∈ range (n / (2 * a)), (A.filter fun x => x / (2 * a) = q).card :=
            sum_le_sum fun q hq => hall q hq
    omega
  obtain ⟨q, hq, hcard⟩ := hex
  have hq' : q + 1 ≤ n / (2 * a) := mem_range.mp hq
  have hle : q * (2 * a) + 2 * a ≤ n := by
    calc q * (2 * a) + 2 * a
        = (q + 1) * (2 * a) := by ring
      _ ≤ n / (2 * a) * (2 * a) := Nat.mul_le_mul_right (2 * a) hq'
      _ ≤ n := Nat.div_mul_le_self n (2 * a)
  refine ⟨q * (2 * a), by omega, hle, ?_⟩
  refine (card_le_card ?_).trans hcard
  intro x hx
  rw [mem_filter] at hx ⊢
  refine ⟨hx.1, Nat.div_eq_of_lt_le hx.2.1 ?_⟩
  linarith [hx.2.2]

end RulerInterval.Relative.Fine
