import Counting.Relative.FineTail
import Counting.Interval.CriticalBound

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S : ℕ}

open Filter Critical Layers.Scale MarkTilt Soft Deletion

lemma control : ∀ᶠ K in atTop, Control lmCap 0 K := by
  filter_upwards [threshold_bounds] with K h
  have hi (i : ℕ) : (lmCap i:ℝ) ≤ i := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hf : factor 0 K = 1 := by simp [factor]
  refine ⟨?_,fun i _ _ => by simpa [hf] using hi i,fun i _ => by simpa [hf] using hi i,
    h.2.1,by simp [hf]⟩
  intro i hh
  have hu : (i:ℝ) ≤ unit 2 K := (Nat.cast_le.mpr hh.le).trans h.2.1
  linarith [hi i,Nat.cast_nonneg (α:=ℝ) i]

set_option maxHeartbeats 800000 in
lemma cost_limit (h : Control lmCap 0 K) (hk : 30 ≤ K) (hl : 4 ≤ log K)
    (hn : (n:ℝ) ≤ ((K:ℝ)+1)^3/3) :
    bill K n + 18*log K ≤ mainTerm 1 K + Critical.rate 1 0 K*MarkTilt.size K := by
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have hy : 0 < log K := by linarith
  let β := 1*log K/K
  have hβ : 0 < β := by unfold β; positivity
  have ha := positive hk
  have he : β*K = 1*log K := div_mul_cancel₀ _ hp.ne'
  have hb : β = 4*temp K := by unfold β temp; ring
  have hm := h.cost_bound hp ha hb (show β*K = log K+0 by linarith) (by linarith) (6*K)
  have he' : β*((n:ℝ) - K*((K:ℝ)+1)*(2*K+1)/6) ≤ 2*β*(K:ℝ)^2 := by
    have hu : (n:ℝ) - K*((K:ℝ)+1)*(2*K+1)/6 ≤ 2*(K:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hu hβ.le]
  have hb' : β*n + bulk β K ≤ mainTerm 1 K + 2*β*(K:ℝ)^2 + K*log K := by
    unfold bulk mainTerm
    linarith only [he',congrArg (fun z : ℝ => z*((K:ℝ)*(K+1)/2)) he,
      mul_le_mul_of_nonneg_left hl hp.le,hp]
  rw [expand_rate one_pos hp hy (by linarith)]
  unfold bill W cost
  unfold cost at hm
  rw [← hb] at hm ⊢
  have ha' : temp K = β/4 := by linarith
  rw [ha'] at hm ⊢
  generalize hβ' : 1*log K/K = b
  change β = b at hβ'
  subst b
  linarith only [hm,hb',congrArg (fun z : ℝ => z*K) he,mul_le_mul_of_nonneg_right hk' hy.le,hy]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.cost_limit
