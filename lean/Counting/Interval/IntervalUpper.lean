import Counting.Interval.IntervalSets
import Counting.Interval.IntervalRows

namespace RulerInterval
open Finset Real Greedy
noncomputable section

theorem Certificate.all_lengths {K n : ℕ} {β : ℝ} {w h : ℕ → ℝ}
    (C : Certificate K n β w h) (f : ℕ → ℕ) :
    ((sets n f).card:ℝ) ≤ 1 + (n:ℝ)*((n:ℝ)+1)*(h K * exp (cost β w K n f)) := by
  obtain ⟨S,hcard,hg⟩ := encode_sets n f
  let R := range (n+1)
  let L := fun m => S.filter (fun g => g.length = m)
  have he : S.card = ∑ m ∈ R, (L m).card := by
    exact card_eq_sum_card_fiberwise (f:=List.length)
      (fun g h => mem_range.mpr (Nat.lt_succ_of_le (hg g h).2.2.1))
  have hb (m : ℕ) : ((L m).card:ℝ) ≤ h K * exp (cost β w K n f) := by
    have hm (g) (hl : g ∈ (L m).toList) :=
      mem_filter.mp (Finset.mem_toList.mp hl : g ∈ S.filter (fun g => g.length = m))
    rw [← Finset.length_toList]
    exact C.fixed_length f _ (Finset.nodup_toList _) m
      (fun g hl => (hm g hl).2) (fun g hl => (hg g (hm g hl).1).1)
      (fun g hl => (hg g (hm g hl).1).2.1) (fun g hl => (hg g (hm g hl).1).2.2.2)
  have hi : ((sets n f).card:ℝ) ≤ 1 + (n:ℝ)*S.card := by exact_mod_cast hcard
  apply hi.trans
  rw [he,Nat.cast_sum,mul_assoc]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [R] using (sum_le_sum (s:=R) (fun m _ => hb m))

theorem upper {K : ℕ} {δ : ℝ} (h : Ready K δ) (n : ℕ) (f : ℕ → ℕ) :
    ((sets n f).card:ℝ) ≤ 1 + (n:ℝ)*((n:ℝ)+1)*K *
      exp (cost (rate K δ) (price K δ) K n f) := by
  apply ((h.certificate n).all_lengths f).trans
  rw [mul_assoc _ (K:ℝ)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (h.hcap K) (exp_pos _).le) (by positivity)) _

end
end RulerInterval
#print axioms RulerInterval.upper
