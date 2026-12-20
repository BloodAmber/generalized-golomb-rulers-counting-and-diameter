import Counting.Relative.FineTail

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S : ℕ}

lemma gap_cost {g : List ℕ} (hp : ∀ x ∈ g, 0 < x) (K : ℕ) :
    (K:ℝ)*g.length ≤ g.sum + (g.map (deficit K)).sum := by
  induction g with
  | nil => simp
  | cons x g ih =>
    obtain ⟨hx,hg⟩ := List.forall_mem_cons.mp hp
    have h : (K:ℝ) ≤ x + deficit K x := by
      unfold deficit
      split
      · linarith
      next hh =>
        simp only [mem_Icc] at hh
        rw [add_zero]
        exact Nat.cast_le.mpr (by omega)
    simp only [List.length_cons,List.sum_cons,List.map_cons,Nat.cast_add,Nat.cast_one]
    linarith [ih hg]

lemma span_bound (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hn : (n:ℝ) ≤ ((K:ℝ)+1)^3/3) (hh : 2*(6*K) ≤ H) (hs : S ≤ n) (hm : m < n) :
    (short H m S:ℝ) - N m S ≤ (K:ℝ)^6 *
      exp (bill K n + toll K*(2*(K:ℝ)^2) - H*(log K/6)) := by
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have hn' : (n:ℝ) ≤ (K:ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg (K:ℝ))]
  by_cases he : (partialWords H m S).Nonempty
  · obtain ⟨g,hg⟩ := he
    obtain ⟨h1,h2,h3,h4⟩ := (short_words _ _ _ _).mp hg
    have ht := gap_cost h1 K
    rw [h2,h4] at ht
    have hu : (m:ℝ) ≤ 2*(K:ℝ)^2 := by
      apply le_of_mul_le_mul_left _ hp
      linarith [deficit_cost (le_refl K) (show legalTo K g from fun i hi => h3 i (by omega)),
        (Nat.cast_le.mpr hs : (S:ℝ) ≤ n)]
    apply (interval_tail hk hl (hn'.trans (pow_le_pow_right₀ (by linarith) (by decide))) hh hs m).trans
    apply mul_le_mul _ _ (exp_pos _).le (by positivity)
    · have hy : Y K (2*(6*K)) ≤ (K:ℝ)^2 := by
        rw [Y,Soft.height,if_neg (by simp only [mem_Icc]; omega)]
        push_cast
        nlinarith
      have hj : (m:ℝ)+1 ≤ (K:ℝ)^4 := le_trans (by exact_mod_cast (show m+1 ≤ n by omega))
        (hn'.trans (pow_le_pow_right₀ (by linarith) (by decide)))
      rw [show (K:ℝ)^6 = (K:ℝ)^4*K^2 by ring]
      exact mul_le_mul hj hy (zero_le_one.trans (MarkTilt.height_one (positive hk) _ _)) (by positivity)
    exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ toll K by unfold toll; positivity)])
  rw [partial_eq,not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  exact le_trans (by simp : (0:ℝ)-N m S ≤ 0) (by positivity)

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.span_bound
