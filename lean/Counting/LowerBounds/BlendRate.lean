import Counting.LowerBounds.BlendFlow
import Mathlib.Data.Complex.ExponentialBounds

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

open Shannon
local notation "D" => letters k r

set_option maxHeartbeats 1000000 in
theorem improved {m : ℕ} {Y : ℝ} (hr : 100 ≤ r) (hs : 10000*r ≤ k)
    (hw : (r:ℝ)*log (k+r:ℕ) ≤ (k:ℝ)/158)
    (hm : ((k+r:ℕ):ℝ)^2/2 - 100*(r:ℝ)^2 ≤ m)
    (hu : (m:ℝ) ≤ (k:ℝ)^2) (hz : (m:ℝ) ≤ ∑ i ∈ D, mass k r i)
    (hc : (m:ℝ) * flowEntropy D (mass k r) (edge k r) ≤
      (∑ i ∈ D, mass k r i) * (Y + 1 + 2/(k:ℝ)^2*(m*log k))) :
    mainTerm 1 (k+r) + 2*(r:ℝ)*k/3 ≤ Y := by
  have hR : 100 ≤ (r:ℝ) := by exact_mod_cast hr
  have hk : 10000*(r:ℝ) ≤ k := by exact_mod_cast hs
  have hp : 0 < (k:ℝ) := by linarith
  have h1 := mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) r)
  have h2 := mul_le_mul_of_nonneg_right hR hp.le
  have h3 : 0 ≤ log (k+r:ℕ) := log_nonneg (by exact_mod_cast (show 1 ≤ k+r by omega))
  have h4 : 0 ≤ log k := log_nonneg (by linarith)
  have h5 : 2/(k:ℝ)^2*(m*log k) ≤ 2*k := by
    rw [← mul_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hu h4,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) (sq_nonneg (k:ℝ)),sq_nonneg (k:ℝ)]
  have ha : 1.37*(r:ℝ)*k ≤ 2*(r:ℝ)*(k-12*(r:ℝ))*log 2 := by
    have hb : 0 ≤ 2*(r:ℝ)*(k-12*(r:ℝ)) := mul_nonneg (by positivity) (by linarith)
    linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le hb,sq_nonneg (r:ℝ)]
  have hh : 0 ≤ overhead k r - 1.37*(r:ℝ)*k := by
    unfold overhead
    push_cast
    nlinarith [sq_nonneg ((k:ℝ)-4*r)]
  let Z := ∑ i ∈ D, mass k r i
  have hZ : 0 < Z := by
    change (m:ℝ) ≤ Z at hz
    push_cast at hm
    nlinarith [sq_pos_of_pos hp]
  have hb : (m:ℝ)*log (k+r:ℕ) - (overhead k r - 1.37*(r:ℝ)*k) ≤
      Y + 1 + 2/(k:ℝ)^2*(m*log k) := by
    apply le_of_mul_le_mul_left _ hZ
    unfold Z
    have hf := flow_gain (show Size k r from ⟨by omega,by omega⟩)
    linarith only [hc,mul_le_mul_of_nonneg_right hz hh,
      mul_le_mul_of_nonneg_left (show _ ≤ flowEntropy D (mass k r) (edge k r)
        from (add_le_add_left ha _).trans hf) (Nat.cast_nonneg (α:=ℝ) m)]
  have hd : ((k+r:ℕ):ℝ)/4 + 114*(r:ℝ)^2 + 1 + 2*k ≤ (r:ℝ)*k/20 := by
    push_cast
    linarith
  unfold mainTerm
  unfold overhead at hb
  linarith only [hb,hd,h5,mul_le_mul_of_nonneg_right hm h3,
    mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) r),h2,hp]

end RulerInterval.Blend
#print axioms RulerInterval.Blend.improved
