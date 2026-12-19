import Counting.LowerBounds.BlendBands

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

local notation "D" => letters k r
open Shannon

lemma row_gain (h : Size k r) (hi : i ∈ D) :
    mass k r i * log (base k r i) + bonus k r i ≤
    (∑ j ∈ D, info (edge k r i j)) - info (mass k r i) := by
  have hp := positive h hi
  have hb := (base_bounds h hi).1
  by_cases hu : i ≤ k
  · have hl := log_le_log hb (base_le (r:=r) hu)
    conv_rhs => rhs; unfold info
    linarith [bands h hi hu,mul_le_mul_of_nonneg_left hl hp.le]
  have hh : i ∈ Ioc k (k+2*r) := mem_Ioc.mpr ⟨lt_of_not_ge hu,(mem_Icc.mp hi).2⟩
  have htop : ∑ j ∈ D, info (edge k r i j) = mass k r i * log 2 := by
    rw [mass,sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [edge_symm,upper_edge hj hh,info,log_div one_ne_zero (by norm_num),log_one]
    ring
  have hd : base k r i ≤ 2*mass k r i := by
    rw [mass_formula,if_neg hu,if_pos (mem_Icc.mp hi).2,zero_add,mul_div_cancel₀ _ (by norm_num)]
    unfold base degree
    exact_mod_cast (show min i (k-6*r) ≤ min i (k+2*r+1-6*r) by omega)
  have hl := log_le_log hb hd
  rw [log_mul (by norm_num) hp.ne'] at hl
  rw [htop,bonus,if_neg (show i ∉ Icc (6*r) (k-6*r) by simp only [mem_Icc]; omega),info]
  linarith [mul_le_mul_of_nonneg_left hl hp.le]

lemma flow_gain (h : Size k r) :
    (∑ i ∈ D, mass k r i)*log (k+r:ℕ) - overhead k r +
      2*(r:ℝ)*(k-12*(r:ℝ))*log 2 ≤ flowEntropy D (mass k r) (edge k r) := by
  have hh (i) (hi : i ∈ D) :
      mass k r i * log (k+r:ℕ) - i*penalty k r i + bonus k r i ≤
        (∑ j ∈ D, info (edge k r i j)) - info (mass k r i) := by
    have hp : 0 ≤ penalty k r i := sub_nonneg.mpr (log_le_log (base_bounds h hi).1
      ((base_bounds h hi).2.trans (Nat.cast_le.mpr (Nat.le_add_right k r))))
    have ha := mul_le_mul_of_nonneg_right (mass_bounds h hi).2.1 hp
    unfold penalty at ha ⊢
    linarith [row_gain h hi]
  have ht := sum_le_sum hh
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul] at ht
  unfold flowEntropy
  linarith [bonus_sum h,penalty_bound h]

end RulerInterval.Blend
#print axioms RulerInterval.Blend.flow_gain
