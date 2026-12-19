import Diameter.Sublinear.SublinearSingles
noncomputable section
namespace Sublinear.Settings
open Finset Real
variable (s : Settings)

lemma H_upper (i : s.Letter) : s.H i ≤ 2*s.K := by
  have hi := s.index i
  have h : (i.val:ℝ) ≤ s.K := Nat.cast_le.mpr (mem_Icc.mp hi).2
  have hu : s.δ ≤ 1/2 := by linarith [s.upperBound]
  have he := (retained_bounds s.lower s.upperBound s.cut hi).2.trans
    (target_bounds s.lower hu hi).2
  unfold H
  linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg s.K (α:=ℝ))]

lemma Z_upper : s.Z ≤ 2*(s.K:ℝ)^2 := by
  have hc : Fintype.card s.Letter ≤ s.K := by
    simp only [Letter,Fintype.card_coe,Nat.card_Icc]; omega
  unfold Z
  refine (sum_le_sum (fun i _ => s.H_upper i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  have h : (Fintype.card s.Letter:ℝ) ≤ s.K := Nat.cast_le.mpr hc
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg s.K (α:=ℝ))]

lemma scaled_H (i : s.Letter) :
    (s.K:ℝ)^(-s.δ) * s.H i ≤ (i.val:ℝ)^(1-s.δ) := by
  have hp : 0 < (s.K:ℝ) := Nat.cast_pos.mpr s.size
  have hi : 0 < (i.val:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (s.index i)).1
  refine (mul_le_mul_of_nonneg_left (retained_bounds s.lower s.upperBound s.cut
    (s.index i)).2 (by positivity : 0 ≤ (s.K:ℝ)^(-s.δ))).trans ?_
  unfold target
  rw [rpow_neg hp.le,div_rpow hp.le hi.le,rpow_sub hi,rpow_one]
  exact le_of_eq (by field_simp)

lemma mean_bound (i : s.Letter) {m : ℕ} {c η : ℝ} (hc : 0 < c)
    (he : 0 < η) (he' : 4*η ≤ 1)
    (hm : (m:ℝ) ≤ (1-4*η)*c*(s.K:ℝ)^(-s.δ)*s.Z) :
    m*(1+η)*(s.H i/s.Z) ≤ (1-3*η)*c*(i.val:ℝ)^(1-s.δ) := by
  have hz := s.Z_pos
  have hi := s.H_pos i
  have hn : 0 ≤ 1-4*η := by linarith
  calc
    _ ≤ ((1-4*η)*c*(s.K:ℝ)^(-s.δ)*s.Z)*(1+η)*(s.H i/s.Z) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity)
    _ = ((1-4*η)*(1+η))*c*((s.K:ℝ)^(-s.δ)*s.H i) := by field_simp; ring
    _ ≤ (1-3*η)*c*(i.val:ℝ)^(1-s.δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith) hc.le)
        (s.scaled_H i) (by positivity) (mul_nonneg (by linarith) hc.le)

end Sublinear.Settings
#print axioms Sublinear.Settings.mean_bound
#print axioms Sublinear.Settings.Z_upper
