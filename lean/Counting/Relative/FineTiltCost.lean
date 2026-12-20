import Counting.Relative.FineTiltTail
import Counting.Relative.FineSizeRatio

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

open Critical Soft Deletion

set_option maxHeartbeats 1200000 in
lemma tilt_cost (h : Control lmCap 0 K) (hc : 0 < c) (hk : 30 ≤ K) (hl : 4 ≤ log K)
    (hu : 4 ≤ c*log K) (hn : (n:ℝ) ≤ ((K:ℝ)+1)^3/3) (R m : ℕ) :
    tiltBill K R c n - bias K c*m + 18*log K ≤
    mainTerm 1 K + (Critical.rate c 0 K+(c-1)*gapDeficit K (m+1))*MarkTilt.size K := by
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have hy : 0 < log K := by linarith
  let β := c*log K/K
  have hβ : 0 < β := by unfold β; positivity
  have ha : 0 < heat K c := by unfold heat; positivity
  have he : β*K = c*log K := div_mul_cancel₀ _ hp.ne'
  have hb : β = 4*heat K c := by unfold β heat; ring
  have hm := h.cost_bound hp ha hb (show β*K = log K+bias K c by unfold bias; linarith) (by linarith) (R*K)
  have he' : β*((n:ℝ) - K*((K:ℝ)+1)*(2*K+1)/6) ≤ 2*β*(K:ℝ)^2 := by
    have hu : (n:ℝ) - K*((K:ℝ)+1)*(2*K+1)/6 ≤ 2*(K:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hu hβ.le]
  have hb' : β*n + bulk β K ≤ mainTerm 1 K + bias K c*((K:ℝ)*(K+1)/2) + 2*β*(K:ℝ)^2 + K*log K := by
    unfold bulk mainTerm bias
    linarith only [he',congrArg (fun z : ℝ => z*((K:ℝ)*(K+1)/2)) he,
      mul_le_mul_of_nonneg_left hl hp.le,hp]
  rw [add_mul (Critical.rate c 0 K),expand_rate hc hp hy hu]
  unfold tiltBill price cost
  unfold cost at hm
  rw [← hb] at hm ⊢
  have ha' : heat K c = β/4 := by linarith
  rw [ha'] at hm ⊢
  generalize hβ' : c*log K/K = b
  change β = b at hβ'
  subst b
  have hg : (c-1)*gapDeficit K (m+1)*MarkTilt.size K =
      bias K c*((K:ℝ)^2/2-((m:ℝ)+1)) := by
    unfold gapDeficit unit MarkTilt.size bias
    push_cast
    field_simp
    ring
  rw [hg]
  unfold bias at *
  linarith only [hm,hb',congrArg (fun z : ℝ => z*K) he,mul_le_mul_of_nonneg_right hk' hy.le,hy,
    mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ c*log K),show 0 ≤ c*log K by positivity]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.tilt_cost
