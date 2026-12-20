import Counting.Interval.CriticalRate
import Counting.LowerBounds.DeletionSize

noncomputable section
namespace RulerInterval.Critical
open Finset Real Filter Layers.Scale Deletion MarkTilt Soft
open scoped Topology
variable {f : ℕ → ℕ} {r s c a t β : ℝ} {K n x : ℕ}

variable {u : ℝ}

set_option maxHeartbeats 800000 in
theorem bound (h : Control f r K) (hc : 0 < c) (hk : 4 ≤ (K:ℝ)) (hl : 4 ≤ log K)
    (hb : 4 ≤ c*log K) (hn : (n:ℝ) ≤ ((K:ℝ)+1)^3/3)
    (S : Finset (Finset ℕ)) (sub : S ⊆ sets n f)
    (bad : ∀ A ∈ S, u ≤ (1-c)*deficit K A) :
    (S.card:ℝ) ≤ exp (mainTerm 1 K+(rate c r K-u)*size K) := by
  have hp : 0 < (K:ℝ) := by linarith
  have hy : 0 < log K := by linarith
  let β := c*log K/K
  let t := (c-1)*log K
  have hβ : 0 < β := by unfold β; positivity
  have ha : 0 < β/4 := by positivity
  have he : β*K = c*log K := div_mul_cancel₀ _ hp.ne'
  have ht : β*K = log K+t := by unfold t; linarith
  have hm := h.cost_bound hp ha (show β = 4*(β/4) by ring) ht (he.symm ▸ hb : 4 ≤ β*K) n
  have hv := MarkTilt.all ha t f S sub (fun A h => mark_charge hc hk hy A (bad A h))
  apply hv.trans
  rw [← exp_log (by positivity : 0 < ((n:ℝ)+1)^3),← exp_add,exp_le_exp,log_pow]
  push_cast
  rw [sub_mul (rate c r K),expand_rate hc hp hy hb]
  have he' : β*((n:ℝ) - K*((K:ℝ)+1)*(2*K+1)/6) ≤ 2*β*(K:ℝ)^2 := by
    have hu : (n:ℝ) - K*((K:ℝ)+1)*(2*K+1)/6 ≤ 2*(K:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hu hβ.le]
  have hb' : β*n + bulk β K ≤ mainTerm 1 K + t*((K:ℝ)*(K+1)/2) +
      2*β*(K:ℝ)^2 + K*log K := by
    unfold bulk mainTerm
    linarith only [he',congrArg (fun z : ℝ => z*((K:ℝ)*(K+1)/2)) ht,
      mul_le_mul_of_nonneg_left hl hp.le,hp]
  generalize hβ' : c*log K/K = b
  change β = b at hβ'
  subst b
  unfold t at *
  linarith only [hm,hb',log_size hk hn,congrArg (fun z : ℝ => z*K) he,
    mul_le_mul_of_nonneg_right hk hy.le,show 0 ≤ (K:ℝ)*log K by positivity]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.bound
