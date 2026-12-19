import Diameter.SublinearBounds.SublinearSegments
import Diameter.SublinearBounds.SublinearRate
noncomputable section
namespace Sublinear.Settings
open Finset Real RulerWindowTV RulerMixing Classical
variable (s : Settings) {m u r : ℕ} {c η : ℝ}

lemma event_nonneg (E : (Fin r → s.Letter) → Bool) :
    0 ≤ s.eventMass E :=
  pushforward_nonneg E (isProb_markovPathFromDist s.chain s.π_prob r).nonneg _

theorem double_mean (hK : 100 ≤ s.K) (hu : 1 ≤ u) (hk : u ≤ s.K)
    (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1)
    (hm : (m:ℝ) ≤ (1-4*η)*c*(s.K:ℝ)^(-s.δ)*s.Z) :
    m*(1+η)*(s.eventMass (s.pairHit u)+s.eventMass (s.tripleHit u)) ≤
      (1-3*η)*c*((s.K:ℝ)+u)^(1-s.δ) := by
  let q := s.eventMass (s.pairHit u)+s.eventMass (s.tripleHit u)
  have hq : 0 ≤ q := add_nonneg (s.event_nonneg _) (s.event_nonneg _)
  have hp : 0 < (s.K:ℝ) := Nat.cast_pos.mpr s.size
  have h1 : (s.K:ℝ)^(-s.δ)*(s.Z*q) ≤ ((s.K:ℝ)+u)^(1-s.δ) := by
    have ht : s.Z*q ≤ s.K*(1+(u:ℝ)/s.K)^(1-s.δ) :=
      (le_add_of_nonneg_right (by positivity)).trans (s.joint_margin hK hu hk)
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (s.K:ℝ)^(-s.δ))).trans ?_
    rw [← mul_assoc,mul_comm ((s.K:ℝ)^(-s.δ))]
    have heq : (s.K:ℝ)*(s.K:ℝ)^(-s.δ) = (s.K:ℝ)^(1-s.δ) := by
      rw [sub_eq_add_neg,rpow_add hp,rpow_one]
    rw [heq,← mul_rpow hp.le (by positivity),mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
  have hz := s.Z_pos
  have hn : 0 ≤ 1-4*η := by linarith
  calc
    _ ≤ ((1-4*η)*c*(s.K:ℝ)^(-s.δ)*s.Z)*(1+η)*q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity)) hq
    _ = ((1-4*η)*(1+η))*c*((s.K:ℝ)^(-s.δ)*(s.Z*q)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) hc.le)
      h1 (by positivity) (mul_nonneg (by linarith) hc.le)

def threshold (E : (Fin r → s.Letter) → Bool) (m gap : ℕ) (η t : ℝ) :=
  (gap:ℝ)+1 + m*(1+η)*(s.eventMass E + 2/(s.K:ℝ)^3) + t

def excessPaths (E : (Fin r → s.Letter) → Bool) (m gap : ℕ) (η t : ℝ) :=
  univ.filter (fun w : Fin m → s.Letter =>
    s.threshold E m gap η t ≤ s.score E (range (m+1-r)) w)

lemma excessPaths_tail (E : (Fin r → s.Letter) → Bool) (hr : 1 ≤ r)
    (hm : r ≤ m+1) (gap : ℕ) (hg : 40*log s.K ≤ (gap:ℝ)) (he : 0 < η) (t : ℝ) :
    ∑ w ∈ s.excessPaths E m gap η t, markovPathDist s.chain m w ≤
      ((r+gap:ℕ):ℝ)*exp (-(log (1+η)*t/((r+gap:ℕ):ℝ))) := by
  refine le_trans ?_ (s.all_windows E (m+1-r) gap (by omega : m+1-r+r ≤ m+1) (by omega) hg he t)
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => (isProb_markovPathDist s.chain m).nonneg w)
  intro w hw
  have h := (mem_filter.mp hw).2
  refine mem_filter.mpr ⟨mem_univ _,le_trans ?_ h⟩
  have hn : ((m+1-r:ℕ):ℝ) ≤ m := by exact_mod_cast (show m+1-r ≤ m by omega)
  have := s.event_nonneg E
  unfold threshold
  exact add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn (by positivity)) (by positivity)) _) _

end Sublinear.Settings
#print axioms Sublinear.Settings.double_mean
#print axioms Sublinear.Settings.excessPaths_tail
