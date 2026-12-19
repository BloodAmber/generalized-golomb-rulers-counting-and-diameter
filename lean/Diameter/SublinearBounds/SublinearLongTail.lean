import Diameter.Sublinear.SublinearLink
import Diameter.Sublinear.SublinearParity

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV Real Greedy
variable (s : Settings) {n d : ℕ} {u : ℝ}

theorem long_joint (hd : 2*s.K < d) (hu : 0 ≤ u) (f : ℕ → ℕ) (B : ℝ) (n : ℕ) :
    ∑ w ∈ univ.filter (fun w : Fin (n+3) → s.Letter =>
      f d < (segSums (s.gaps w)).count d ∧ s.total (s.ratePair d) n w ≤ B),
      markovPathDist s.chain (n+3) w ≤
      exp (((exp u-1)*B - u*(f d))/2) := by
  rw [show ((exp u-1)*B - u*(f d))/2 = -((u*(f d) - (exp u-1)*B)/2) by ring]
  refine parity_tail _ _ _ (isProb_markovPathDist s.chain (n+3)).nonneg
    (s.phase_bound hd hu (n+1)) (s.prev_bound hd hu n) _ _ ?_
  intro w hw
  obtain ⟨hf,hb⟩ := (mem_filter.mp hw).2
  have hc : (f d:ℝ)+1 ≤ (segSums (s.gaps w)).count d := by exact_mod_cast hf
  refine le_trans ?_ (s.phase_count hd hu w)
  linarith [mul_le_mul_of_nonneg_left hc hu,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (one_le_exp hu))]

end Sublinear.Settings
#print axioms Sublinear.Settings.long_joint
