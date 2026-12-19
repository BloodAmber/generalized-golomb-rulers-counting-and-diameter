import Diameter.SublinearBounds.SublinearExcess

noncomputable section
namespace Sublinear.Settings
open Finset Real
variable (s : Settings) {u y : ℕ}

theorem middle_weight (hu : 1 ≤ u) (hk : u ≤ s.K) (hy : y ∈ Icc 1 s.K) :
    ∑ w ∈ s.middle u y, s.tripleWeight w ≤
      (1+18/100000)*(((u:ℝ)-1)/s.K + s.penalty y) := by
  have hp : 0 < (y:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hy).1
  have hK : 0 < (s.K:ℝ) := Nat.cast_pos.mpr s.size
  have hc : ((s.middle u y).card:ℝ) ≤ y*(((u:ℝ)-1)/s.K) := by
    rw [← mul_div_assoc,le_div_iff₀ hK]
    exact s.middle_card hu hk hy
  have h0 := (s.end_excess u hy (a:=0) (Or.inl rfl)).trans (s.excess_budget hy)
  have h2 := (s.end_excess u hy (a:=2) (Or.inr rfl)).trans (s.excess_budget hy)
  calc
    _ ≤ ∑ w ∈ s.middle u y, (1+18/100000:ℝ) *
        (1+(s.excess y (w 0).val+s.excess y (w 2).val)/2) / y := by
      apply sum_le_sum
      intro w hw
      refine (s.triple_point hw).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hp.le)
      unfold excess
      linarith [mul_nonneg (sq_nonneg (s.D y))
        (sq_nonneg (s.D (w 0).val - s.D (w 2).val))]
    _ ≤ _ := by
      rw [← sum_div,← mul_sum,sum_add_distrib,← sum_div,sum_add_distrib,
        sum_const,nsmul_eq_mul,mul_one,div_le_iff₀ hp]
      linarith

theorem triple_bound (hu : 1 ≤ u) (hk : u ≤ s.K) :
    s.Z*s.eventMass (s.tripleHit u) ≤
      (1+18/100000)*((u:ℝ)-1 + 10*s.δ*s.K) := by
  have hK : 0 < (s.K:ℝ) := Nat.cast_pos.mpr s.size
  rw [triple_mass]
  refine (sum_le_sum (fun y hy => s.middle_weight hu hk hy)).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
    mul_div_cancel₀ _ hK.ne']
  exact mul_le_mul_of_nonneg_left (add_le_add_left s.total_penalty _) (by norm_num)

end Sublinear.Settings
#print axioms Sublinear.Settings.triple_bound
