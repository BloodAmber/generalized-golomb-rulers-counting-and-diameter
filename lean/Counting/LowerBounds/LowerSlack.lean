import Counting.LowerBounds.LowerProbability
import Counting.Interval.IntervalAsymptotic

namespace RulerInterval
open Real Finset
noncomputable section
variable {K L : ℕ}
local notation "D" => Icc L K
local notation "d" => degree K L

lemma degree_total (hl : 1 ≤ L) :
    (K:ℝ)^2/2 - K*L ≤ ∑ i ∈ D, (d i:ℝ) := by
  have h (i) (hi : i ∈ Icc 1 K) : (i:ℝ) ≤ stockR K L i + L := by
    have hx := mem_Icc.mp hi
    unfold stockR inventory degree
    split <;> simp only [mem_Icc] at * <;> exact_mod_cast (by omega)
  have he : (∑ i ∈ Icc 1 K, stockR K L i) = ∑ i ∈ D, (d i:ℝ) := by
    have hh := total_eq (K:=K) hl
    simp only [RulerScaling.totalMass,RulerScaling.prefixSum,Nat.add_sub_cancel] at hh
    rw [← hh]
    exact sum_congr rfl fun i hi => by simp [stockR,inventory,hi]
  have ht := sum_le_sum h
  rw [linear_sum,sum_add_distrib,he,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at ht
  linarith [Nat.cast_nonneg (α:=ℝ) K]

def reduced (c η : ℝ) := c-(3*c+3)*η

lemma capacity_slack {c η : ℝ} (hc : 0 < c) (he : 0 < η) (hlow : 1 ≤ η*L)
    {f : ℕ → ℕ} (hf : ∀ i, L ≤ i → (c-η)*i ≤ (f i:ℝ)) :
    ∀ i, L ≤ i → (1+η)*reduced c η*i+1 ≤ (f i:ℝ) := by
  intro i hi
  have ha : 1 ≤ η*i := hlow.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) he.le)
  apply le_trans _ (hf i hi)
  unfold reduced
  linarith [show 0 ≤ c*η*i by positivity,show 0 ≤ (3*c+3)*η^2*i by positivity]

lemma size_slack {k c η : ℝ} (hk : 1 ≤ k) (hc : 0 < c) (he : 0 < η)
    (hlow : 1 ≤ η*k) :
    reduced c η * (k*(k+1)*(2*k+1)/6) < c*k^3/3 := by
  have hp : 0 < k := by linarith
  unfold reduced
  linarith [mul_le_mul_of_nonneg_right hlow (show 0 ≤ c*k^2 by positivity),
    mul_le_mul_of_nonneg_left hk (show 0 ≤ c*k by positivity),
    show 0 < η*(3*c+3)*(3*k^2+k) by positivity,show 0 < η*k^3 by positivity,show 0 < c*k^2 by positivity]

lemma length_slack {k l c η z : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l)
    (hu : l ≤ η*k) (hc : 0 < c) (he : 0 < η) (ht : η ≤ 1/16)
    (hr : 0 < reduced c η) (hlo : 1 ≤ η*l)
    (hz : k^2/2-k*l ≤ z) :
    2*η*k^2 < z ∧
    (c/2-(10*c+10)*η)*k^2 + 1 + (2*reduced c η+4)*η*k^2 ≤ reduced c η*z := by
  have hp : 0 < k := by linarith
  have h1 := mul_le_mul_of_nonneg_right hu hp.le
  have h2 := mul_le_mul_of_nonneg_right ht (sq_nonneg k)
  have h3 : 1 ≤ η*k^2 := by
    have hle : l ≤ k := by linarith [mul_le_mul_of_nonneg_right ht hp.le]
    exact hlo.trans (mul_le_mul_of_nonneg_left (hle.trans (by nlinarith)) he.le)
  have h4 := mul_le_mul_of_nonneg_left hz hr.le
  have h5 := mul_le_mul_of_nonneg_left h1 hc.le
  unfold reduced at *
  constructor
  · linarith [sq_pos_of_pos hp]
  · linarith [show 0 ≤ (3*c+3)*η*k*l by positivity,
      show 0 ≤ (3*c+3)*η^2*k^2 by positivity,show 0 ≤ c*η*k^2 by positivity]

end
end RulerInterval
#print axioms RulerInterval.length_slack
#print axioms RulerInterval.degree_total
