import Diameter.SublinearBounds.SublinearLongUnion
import Diameter.SublinearBounds.SublinearSlack

noncomputable section
namespace Sublinear.Settings
open Real
variable (s : Settings) {n gap : ℕ} {c η : ℝ}

def budgetCoeff (d : ℕ) : ℝ :=
  if 10*d ≤ 21*s.K then 1999/1000 else 2001/1000

lemma sample_scale (hc : 0 < c) (he : 0 < η)
    (hm : (n:ℝ) ≤ (1-4*η)*c*(s.K:ℝ)^(-s.δ)*s.Z) :
    (n:ℝ)*(1+η) ≤ c*(s.K:ℝ)^(-s.δ)*s.Z := by
  have hz := s.Z_pos
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 1+η)).trans ?_
  have h := mul_le_mul_of_nonneg_right (show (1-4*η)*(1+η) ≤ 1 by nlinarith)
    (by positivity : 0 ≤ c*(s.K:ℝ)^(-s.δ)*s.Z)
  linarith

theorem long_cut_bound (d : ℕ) (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1)
    (hm : (n:ℝ) ≤ (1-4*η)*c*(s.K:ℝ)^(-s.δ)*s.Z)
    (hl : 10000 ≤ s.rateScale)
    (hg : (gap:ℝ)+1+8*c ≤ c*(s.K:ℝ)^(1-s.δ)) :
    s.longCut d n gap s.K η (2*(c*(s.K:ℝ)^(1-s.δ))) ≤
      s.rateScale * (s.budgetCoeff d * (c*(s.K:ℝ)^(1-s.δ))) := by
  have hk : 0 < (s.K:ℝ) := Nat.cast_pos.mpr s.size
  have hz := s.Z_pos
  have hs := s.rateScale_pos
  have hp : (s.K:ℝ)^(1-s.δ) = s.K*(s.K:ℝ)^(-s.δ) := by
    rw [sub_eq_add_neg,rpow_add hk,rpow_one]
  have h := s.sample_scale hc he hm
  have hn : (n:ℝ)/s.K ≤ 2*(c*(s.K:ℝ)^(1-s.δ)) := by
    rw [div_le_iff₀ hk,hp]
    have h' := mul_le_mul_of_nonneg_left s.Z_upper
      (by positivity : 0 ≤ c*(s.K:ℝ)^(-s.δ))
    linarith [mul_nonneg (Nat.cast_nonneg n (α:=ℝ)) he.le]
  have hr : 0 ≤ s.rateCoeff d := by unfold rateCoeff; split <;> norm_num
  have hq : n*(1+η)*(s.rateScale * (s.rateCoeff d * s.K / s.Z)) ≤
      s.rateScale*(s.rateCoeff d * (c*(s.K:ℝ)^(1-s.δ))) := by
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ s.rateScale *
      (s.rateCoeff d * s.K / s.Z))).trans (le_of_eq ?_)
    rw [hp]
    field_simp
    ring
  have hb : 5 ≤ s.rateScale * (s.budgetCoeff d - s.rateCoeff d) := by
    unfold budgetCoeff rateCoeff
    split <;> linarith
  unfold longCut weightedCutoff
  linarith [s.mix_cost hc he he' hm,mul_le_mul_of_nonneg_right hb
    (by positivity : 0 ≤ c*(s.K:ℝ)^(1-s.δ))]

end Sublinear.Settings
#print axioms Sublinear.Settings.long_cut_bound
