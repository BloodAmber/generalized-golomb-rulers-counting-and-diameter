import Counting.Interval.MarkTiltScale

noncomputable section
namespace RulerInterval.MarkTilt
open Finset Real Soft
variable {a t : ℝ} {n x y K : ℕ}

open Greedy Filter Layers.Scale
open scoped Topology
variable {c u : ℝ}

lemma mark_charge (hc : 0 < c) (hk : 4 ≤ (K:ℝ)) (hl : 0 < log K)
    (A : Finset ℕ) (hu : u ≤ (1-c)*deficit K A) :
    (c-1)*log K*((K:ℝ)*(K+1)/2) + u*size K - 2*(c+1)*K*log K ≤
      (c-1)*log K*gaps A := by
  have hp : 0 < (K:ℝ) := by linarith
  have hs : 0 < size K := by unfold size; positivity
  rw [deficit,← mul_div_assoc,le_div_iff₀ hs] at hu
  have h1 : (gaps A:ℝ) ≤ A.card := Nat.cast_le.mpr (Nat.sub_le _ _)
  have h2 : (A.card:ℝ) ≤ gaps A + (1:ℝ) := by
    exact_mod_cast (show A.card ≤ gaps A + 1 by unfold gaps; omega)
  linarith only [hu,mul_le_mul_of_nonneg_left h1 hl.le,
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ c*log K by positivity),
    mul_le_mul_of_nonneg_right hk (show 0 ≤ c*log K by positivity),
    show 0 ≤ (K:ℝ)*log K by positivity,show 0 ≤ c*log K by positivity]

set_option maxHeartbeats 600000 in
theorem bound (hc : 0 < c) (hk : 4 ≤ (K:ℝ)) (hl : 4 ≤ log K)
    (hb : 4 ≤ c*log K) (hn : (n:ℝ) ≤ ((K:ℝ)+1)^3/3)
    (S : Finset (Finset ℕ)) (sub : S ⊆ sets n lmCap)
    (bad : ∀ A ∈ S, u ≤ (1-c)*deficit K A) :
    (S.card:ℝ) ≤ exp (mainTerm 1 K+(correction c K-u)*size K) := by
  have hp : 0 < (K:ℝ) := by linarith
  have hy : 0 < log K := by linarith
  let β := c*log K/K
  let t := (c-1)*log K
  have ha : 0 < β/4 := by unfold β; positivity
  have he : β*K = c*log K := div_mul_cancel₀ _ hp.ne'
  have hm := estimate hk hl (show β = 4*(β/4) by ring)
    (show β*K = log K+t by unfold t; linarith) (he.symm ▸ hb : 4 ≤ β*K) ha hn
  have hv := all ha t lmCap S sub (fun A h => mark_charge hc hk hy A (bad A h))
  apply hv.trans
  rw [← exp_log (by positivity : 0 < ((n:ℝ)+1)^3),← exp_add,exp_le_exp,log_pow]
  push_cast
  rw [sub_mul (correction c K),expand hc hp hy hb]
  change _ ≤ mainTerm 1 K + ((24+4*c)*K*log K +
      K*(halfBasel/β) + K*(halfBasel/(β-3/K)) + 1/(β/4)^2 - u*size K)
  unfold t at *
  linarith only [hm,congrArg (fun z : ℝ => z*K) he,
    show 0 ≤ (K:ℝ)*log K by positivity]

end RulerInterval.MarkTilt
#print axioms RulerInterval.MarkTilt.bound
