import Diameter.Sublinear.SublinearMean
import Probability.Concentration.Concentration

noncomputable section
namespace Sublinear.Settings
open Finset Real Adjacency Saturation
variable (s : Settings)

def hit (d : ℕ) (g : List ℕ) (k : s.Letter) : ℝ :=
  if d ∈ suffixSumsPlus k.val g then 1 else 0

lemma hit_moment (d : ℕ) (g : List ℕ) (i : s.Letter) (u : ℝ) :
    ∑ k, s.P i k * exp (u * s.hit d g k) =
      1 + (exp u - 1) * (∑ k ∈ s.candidates d g i, s.P i k) := by
  unfold candidates
  rw [sum_filter,mul_sum]
  conv_rhs => lhs; rw [← (s.P_prob i).sum_eq_one]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : s.K < i.val+k.val
  · by_cases hx : d ∈ suffixSumsPlus k.val g <;> simp [hit,h,hx]
    ring
  · have hz := le_antisymm (not_lt.mp (mt (s.support i k).mp h)) ((s.P_prob i).nonneg k)
    simp [hz]

theorem compensated {d : ℕ} (hd : 2*s.K < d) (a z : s.Letter) (g : List ℕ)
    (hg : AdjOk (s.K+1) (g++[a.val,z.val])) {u : ℝ} (hu : 0 ≤ u) :
    ∑ i : s.Letter, s.P z i * ∑ k : s.Letter, s.P i k *
      exp (u * s.hit d (g++[a.val,z.val,i.val]) k - (exp u-1)*s.localRate d a z) ≤ 1 := by
  let R := (exp u-1)*s.localRate d a z
  have he (i : s.Letter) (k : s.Letter) :
      s.P i k * exp (u*s.hit d (g++[a.val,z.val,i.val]) k - R) =
      (s.P i k * exp (u*s.hit d (g++[a.val,z.val,i.val]) k)) / exp R := by
    rw [exp_sub,mul_div_assoc]
  change ∑ i : s.Letter, s.P z i * ∑ k : s.Letter, s.P i k *
      exp (u * s.hit d (g++[a.val,z.val,i.val]) k - R) ≤ 1
  simp only [he,← sum_div,← mul_div_assoc,hit_moment]
  rw [div_le_one (exp_pos _)]
  simp only [mul_add,mul_one,sum_add_distrib,(s.P_prob z).sum_eq_one]
  simp_rw [mul_left_comm (s.P z _) (exp u-1)]
  rw [← mul_sum,add_comm]
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (s.local_predict hd a z g hg)
    (sub_nonneg.mpr (one_le_exp hu))) _) (add_one_le_exp R)

end Sublinear.Settings
#print axioms Sublinear.Settings.compensated
