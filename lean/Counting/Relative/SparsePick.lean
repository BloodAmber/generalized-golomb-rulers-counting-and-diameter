import Counting.Relative.FineTrim

open Finset
namespace RulerInterval.Relative.Fine

theorem block_pick (A : Finset ℕ) {n a m : ℕ} (ha : 0 < a) (h : A.card < n / a * (m+1)) :
    ∃ t < n, t + a ≤ n ∧ (A.filter fun x => t ≤ x ∧ x < t + a).card ≤ m := by
  have hsum : ∑ q ∈ range (n / a), (A.filter fun x => x / a = q).card ≤ A.card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)
    · intro q₁ _ q₂ _ hne
      exact disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hex : ∃ q ∈ range (n / a), (A.filter fun x => x / a = q).card ≤ m := by
    by_contra hall
    push_neg at hall
    have hge : n / a * (m + 1) ≤ ∑ q ∈ range (n / a), (A.filter fun x => x / a = q).card := by
      calc n / a * (m + 1)
          = ∑ _ ∈ range (n / a), (m + 1) := by simp
        _ ≤ ∑ q ∈ range (n / a), (A.filter fun x => x / a = q).card :=
            sum_le_sum fun q hq => hall q hq
    omega
  obtain ⟨q, hq, hcard⟩ := hex
  have hq' : q + 1 ≤ n / a := mem_range.mp hq
  have hle : q * a + a ≤ n := by
    calc q * a + a
        = (q + 1) * a := by ring
      _ ≤ n / a * a := Nat.mul_le_mul_right a hq'
      _ ≤ n := Nat.div_mul_le_self n a
  refine ⟨q * a, by omega, hle, ?_⟩
  refine (card_le_card ?_).trans hcard
  intro x hx
  rw [mem_filter] at hx ⊢
  refine ⟨hx.1, Nat.div_eq_of_lt_le hx.2.1 ?_⟩
  linarith [hx.2.2]

end RulerInterval.Relative.Fine
