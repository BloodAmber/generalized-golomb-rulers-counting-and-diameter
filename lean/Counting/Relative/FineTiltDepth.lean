import Counting.Relative.FineTiltCost

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

open LMTransfer

lemma tilt_span (h : TiltRange K R c) (hR : R < K) (hc : Critical.Control lmCap 0 K)
    (hc4 : 4 ≤ c*log K) (hn : (n:ℝ) ≤ ((K:ℝ)+1)^3/3)
    (hh : 2*(R*K) ≤ H) (hs : S ≤ n) (hm : m < n) :
    (short H m S:ℝ) - N m S ≤ exp (mainTerm 1 K +
      (Critical.rate c 0 K+(c-1)*gapDeficit K (m+1)+2*(log K)⁻¹)*loss K - H*(log K/6)) := by
  have hk := h.hk
  have hl := h.hl
  have hRK : K ≤ R*K := Nat.le_mul_of_pos_left K h.hr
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
    apply (tilt_tail h (hn'.trans (pow_le_pow_right₀ (by linarith) (by decide))) hh hs m).trans
    have hc' := tilt_cost hc h.pos hk (by linarith) hc4 hn R m
    have hlog : 0 < log K := by linarith
    have ht : toll K*(2*(K:ℝ)^2) = 2*(log K)⁻¹*loss K := by unfold toll loss; field_simp; ring
    have hb : (m+1:ℝ)*height K R c (2*(R*K)) ≤ (K:ℝ)^6 := by
      have hy : height K R c (2*(R*K)) ≤ (K:ℝ)^2 := by
        rw [height,Soft.height,if_neg (by simp only [mem_Icc]; omega)]
        push_cast
        have hr : (R:ℝ)+1 ≤ K := by exact_mod_cast hR
        nlinarith
      have hj : (m:ℝ)+1 ≤ (K:ℝ)^4 := le_trans (by exact_mod_cast (show m+1 ≤ n by omega))
        (hn'.trans (pow_le_pow_right₀ (by linarith) (by decide)))
      rw [show (K:ℝ)^6 = (K:ℝ)^4*K^2 by ring]
      exact mul_le_mul hj hy (zero_le_one.trans (MarkTilt.height_one (heat_pos h) _ _)) (by positivity)
    apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
    rw [← exp_log (pow_pos hp 6),← exp_add,exp_le_exp,log_pow,add_mul (_+_) (2*_)]
    change tiltBill K R c n - bias K c*m + 18*log K ≤
      mainTerm 1 K + (Critical.rate c 0 K+(c-1)*gapDeficit K (m+1))*loss K at hc'
    norm_num
    linarith only [hc',ht,hlog,mul_le_mul_of_nonneg_left hu (show 0 ≤ toll K by unfold toll; positivity)]
  rw [partial_eq,not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
  exact le_trans (by simp : (0:ℝ)-N m S ≤ 0) (exp_pos _).le

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.tilt_span
