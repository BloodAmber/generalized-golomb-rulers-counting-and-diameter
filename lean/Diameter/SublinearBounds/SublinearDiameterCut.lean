import Diameter.Sublinear.SublinearMoments
import Diameter.SublinearBounds.SublinearWitness

noncomputable section
namespace Sublinear.Settings
open Real Finset
variable (s : Settings) {m gap : ℕ} {c η τ : ℝ}

lemma mass_sample (hl : (s.L:ℝ) ≤ τ*s.K) :
    (1/(1-s.δ+1)-2*τ)*(s.K:ℝ)^(1-s.δ+1) ≤ (s.K:ℝ)^(-s.δ)*s.Z := by
  have h := s.mass_lower
  have he := rpow_add_one (Nat.cast_pos.mpr s.size : (0:ℝ) < s.K).ne' (1-s.δ)
  rw [he,div_eq_mul_inv] at h ⊢
  linarith [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (s.K:ℝ)^(1-s.δ))]

theorem diameter_cut (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1)
    (hm : (m:ℝ) ≤ (1-4*η)*c*(s.K:ℝ)^(-s.δ)*s.Z)
    (hg : (gap:ℝ)+1+8*c ≤ c*(s.K:ℝ)^(1-s.δ)) :
    s.K * s.weightedCutoff (s.firstMoment / s.Z / s.K) m gap s.K η
      (c*(s.K:ℝ)^(1-s.δ)) ≤
    c*((s.K:ℝ)^(1-s.δ+1+1)/(1-s.δ+1+1) + 5*(s.K:ℝ)^(1-s.δ+1)) := by
  have hk : 0 < (s.K:ℝ) := Nat.cast_pos.mpr s.size
  have hz := s.Z_pos
  have h := s.sample_scale hc he hm
  have hn : (m:ℝ) ≤ 2*c*(s.K:ℝ)^(1-s.δ+1) := by
    rw [rpow_add_one hk.ne',sub_eq_add_neg,rpow_add hk,rpow_one]
    have h' := mul_le_mul_of_nonneg_left s.Z_upper
      (by positivity : 0 ≤ c*(s.K:ℝ)^(-s.δ))
    linarith [mul_nonneg (Nat.cast_nonneg m (α:=ℝ)) he.le]
  have hf : 0 ≤ s.firstMoment := sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (s.H_pos i).le
  have hq : s.K*(m*(1+η)*(s.firstMoment / s.Z / s.K)) ≤
      c*((s.K:ℝ)^(1-s.δ+1+1)/(1-s.δ+1+1) + (s.K:ℝ)^(1-s.δ+1)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left s.moment_upper hc.le)
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
      (by positivity : 0 ≤ s.firstMoment / s.Z / s.K)) hk.le) (le_of_eq ?_)
    field_simp
    ring
  have hgap := mul_le_mul_of_nonneg_left hg hk.le
  have hmix := mul_le_mul_of_nonneg_left (s.mix_cost hc he he' hm) hk.le
  have ht : (s.K:ℝ)*(m/s.K) = m := by field_simp
  unfold weightedCutoff
  rw [rpow_add_one hk.ne' (1-s.δ)] at hn hq ⊢
  linarith

end Sublinear.Settings
#print axioms Sublinear.Settings.diameter_cut
#print axioms Sublinear.Settings.mass_sample
