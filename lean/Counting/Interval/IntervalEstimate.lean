import Counting.Interval.IntervalCost
import Counting.Interval.WeightedLog

namespace RulerInterval
open Real Finset Filter
noncomputable section

variable {K n : ℕ} {δ c E : ℝ} {f : ℕ → ℕ}
local notation "W" => price K δ
local notation "β" => rate K δ

lemma Ready.charge_sum (h : Ready K δ) (hc : 0 ≤ c) (he : 0 ≤ E)
    (hf : ∀ i ∈ Icc 1 K, (f i:ℝ) ≤ c*i+E) :
    (∑ i ∈ Icc 1 K, (f i:ℝ)*W i) ≤
      c*((K:ℝ)*(K+1)/2*log K - (K:ℝ)*(K-1)/4 +
        (K:ℝ)*(K+1)/2*δ + K*(δ*K) - β*((K:ℝ)*(K+1)*(2*K+1)/6)) +
        K*(E*(log K+1)) := by
  calc
    _ ≤ ∑ i ∈ Icc 1 K, (c*((i:ℝ)*log i + i*δ + δ*K - β*(i:ℝ)^2) + E*(log K+1)) := by
      refine sum_le_sum fun i hi => ?_
      apply le_trans (mul_le_mul_of_nonneg_right (hf i hi) (h.nn i))
      rw [add_mul,mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (h.clipped hi) hc)
        (mul_le_mul_of_nonneg_left (h.price_le hi) he)
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,
        sum_const,sum_const,← sum_mul,← mul_sum,linear_sum,square_sum,
        nsmul_eq_mul,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      linarith [mul_le_mul_of_nonneg_left (weighted_log K) hc]

def mainTerm (c : ℝ) (K : ℕ) := c*(K:ℝ)^2/2*(log K-1/2)

theorem Ready.cost_bound (h : Ready K δ) (hc : 0 ≤ c) (he : 0 ≤ E)
    (hf : ∀ i ∈ Icc 1 K, (f i:ℝ) ≤ c*i+E)
    (hk : 3 ≤ (K:ℝ))
    (hsize : (n:ℝ) ≤ c*((K:ℝ)+1)^3/3) :
    cost β W K n f + 10*log K ≤ mainTerm c K + 2*c*δ*(K:ℝ)^2 +
      (4*c+10+E)*K*(log K+1) := by
  have hd := h.pos
  have hb := h.bp
  have hl := h.logK
  have hk1 : (K:ℝ) ≤ (K:ℝ)^2 := by nlinarith
  have h1 : (n:ℝ) - c*((K:ℝ)*(K+1)*(2*K+1)/6) ≤ 2*c*(K:ℝ)^2 := by
    have hh : ((K:ℝ)+1)^3/3 - (K:ℝ)*(K+1)*(2*K+1)/6 ≤ 2*(K:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hh hc]
  have h2 : β*((n:ℝ) - c*((K:ℝ)*(K+1)*(2*K+1)/6)) ≤ 2*c*K*log K := by
    linarith [mul_le_mul_of_nonneg_left h1 hb.le,
      mul_le_mul_of_nonneg_left h.beta_log (show 0 ≤ 2*c*K by positivity)]
  have h3 := mul_le_mul_of_nonneg_left hk1 (show 0 ≤ c*δ by positivity)
  have h4 := mul_le_mul_of_nonneg_right (show 1 ≤ (K:ℝ) by linarith) hl
  unfold cost mainTerm
  linarith only [h.charge_sum hc he hf,h2,h3,h4,
    show 0 ≤ c*K*log K by positivity,show 0 ≤ c*K by positivity,
    show 0 ≤ (K:ℝ) by positivity]

theorem Ready.estimate (h : Ready K δ) (hc : 0 ≤ c) (he : 0 ≤ E)
    (hf : ∀ i ∈ Icc 1 K, (f i:ℝ) ≤ c*i+E)
    (hk : 3 ≤ (K:ℝ)) (hn : (n:ℝ) ≤ (K:ℝ)^4)
    (hsize : (n:ℝ) ≤ c*((K:ℝ)+1)^3/3) :
    log (sets n f).card ≤ mainTerm c K + 2*c*δ*(K:ℝ)^2 +
      (4*c+10+E)*K*(log K+1) := by
  exact (h.log_card f n hk hn).trans (h.cost_bound hc he hf hk hsize)

end
end RulerInterval
#print axioms RulerInterval.Ready.estimate
#print axioms RulerInterval.Ready.cost_bound
