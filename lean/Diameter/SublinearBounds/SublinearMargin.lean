import Diameter.SublinearBounds.SublinearTriples
import Diameter.Sublinear.SublinearPairBounds
noncomputable section
namespace Sublinear.Settings
open Real
variable (s : Settings) {u : ℕ}

lemma power_margin (hk : u ≤ s.K) :
    (s.K:ℝ)+9/10*u ≤ s.K*(1+(u:ℝ)/s.K)^(1-s.δ) := by
  have hp : 0 < (s.K:ℝ) := Nat.cast_pos.mpr s.size
  let v := (u:ℝ)/s.K
  have hv : 0 ≤ v := by unfold v; positivity
  have hv' : v ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr hk)
  have h : 1+9/10*v ≤ (1+v)^(1-s.δ) := by
    have hx := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ v) s.lower
      (by linarith [s.upperBound])
    rw [rpow_sub (by positivity),rpow_one,le_div_iff₀ (by positivity)]
    have hh : s.δ*v ≤ 1/100*v :=
      mul_le_mul_of_nonneg_right (by linarith [s.upperBound]) hv
    nlinarith [mul_le_mul_of_nonneg_left (hx.trans (add_le_add_left hh _))
      (show 0 ≤ 1+9/10*v by positivity)]
  have he : s.K*v = (u:ℝ) := mul_div_cancel₀ _ hp.ne'
  change _ ≤ (s.K:ℝ)*(1+v)^(1-s.δ)
  linarith [mul_le_mul_of_nonneg_left h hp.le]

theorem joint_margin (hK : 100 ≤ s.K) (hu : 1 ≤ u) (hk : u ≤ s.K) :
    s.Z*(s.eventMass (s.pairHit u)+s.eventMass (s.tripleHit u)) + (s.K:ℝ)/2000000 ≤
      s.K*(1+(u:ℝ)/s.K)^(1-s.δ) := by
  have h0 : (100:ℝ) ≤ s.K := by exact_mod_cast hK
  have h1 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have h2 : (u:ℝ) ≤ s.K := Nat.cast_le.mpr hk
  have hd := mul_le_mul_of_nonneg_right s.upperBound (Nat.cast_nonneg s.K (α:=ℝ))
  have hs := mul_le_mul_of_nonneg_left (sub_nonneg.mpr h1) s.lower
  rw [mul_add]
  apply le_trans _ (s.power_margin hk)
  by_cases hn : 25*u ≤ s.K
  · linarith [s.pair_near hu hn,s.triple_bound hu hk]
  · have h3 : (s.K:ℝ) < 25*u := by exact_mod_cast (lt_of_not_ge hn)
    linarith [s.pair_bound hu hk,s.triple_bound hu hk]

end Sublinear.Settings
#print axioms Sublinear.Settings.joint_margin
