import Counting.LowerBounds.BlendKernel

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

def base (k r i : ℕ) : ℝ := (min i (k-6*r) : ℕ)
def gain (k r : ℕ) : ℝ := (r:ℝ)/(2*k)

lemma base_bounds (h : Size k r) (hi : i ∈ letters k r) :
    0 < base k r i ∧ base k r i ≤ k := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have hr := h.pos
  have hk := h.large
  unfold base
  rw [Nat.cast_pos,Nat.cast_le]
  omega

lemma base_le (hi : i ≤ k) : base k r i ≤ mass k r i := by
  rw [mass_formula,if_pos hi,if_pos (by omega : i ≤ k+2*r)]
  have h1 : base k r i ≤ degree k (6*r) i := by
    rw [base,degree,Nat.cast_le]; omega
  have h2 : base k r i ≤ degree (k+2*r) (6*r) i := by
    rw [base,degree,Nat.cast_le]; omega
  linarith

lemma saving (h : Size k r) (hi : i ∈ letters k r) :
    (∑ j ∈ letters k r, edge k r i j ^ 2) + (r:ℝ)/2 ≤ mass k r i := by
  let U := Ioc k (k+2*r)
  have hr := h.pos
  have hk := h.large
  have hs : U ⊆ letters k r := by
    intro j hj
    simp only [U,letters,mem_Icc,mem_Ioc] at hj ⊢
    omega
  have he : (r:ℝ)/2 = ∑ j ∈ letters k r, if j ∈ U then (1:ℝ)/4 else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,
      show U.card = 2*r by simp [U,Nat.card_Ioc]]
    push_cast
    ring
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ U
  · rw [if_pos hj,upper_edge hi hj]
    norm_num
  rw [if_neg hj]
  nlinarith [(edge_range k r i j).1,(edge_range k r i j).2]

theorem collision (h : Size k r) (hi : i ∈ letters k r) :
    base k r i * (∑ j ∈ letters k r, prob k r i j ^ 2) ≤ 1 - gain k r := by
  have hp := positive h hi
  have hb := (base_bounds h hi).1
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr h.pos
  have hk : (100:ℝ)*r ≤ k := by exact_mod_cast h.large
  have hk' : 0 < (k:ℝ) := by linarith
  simp only [prob,div_pow,← sum_div,← mul_div_assoc]
  rw [div_le_iff₀ (sq_pos_of_pos hp)]
  have hu := (mass_bounds h hi).2.2
  by_cases he : i ≤ k
  · have hs := mul_le_mul_of_nonneg_left (saving h hi) hp.le
    have ha : gain k r * mass k r i ≤ (r:ℝ)/2 := by
      rw [gain,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*(k:ℝ))]
      linarith [mul_le_mul_of_nonneg_left hu hr.le]
    apply (mul_le_mul_of_nonneg_right (base_le (r:=r) he)
      (sum_nonneg (fun j _ => sq_nonneg (edge k r i j)))).trans
    linarith [mul_le_mul_of_nonneg_right ha hp.le]
  have heq : ∑ j ∈ letters k r, edge k r i j ^ 2 = mass k r i / 2 := by
    rw [mass,Finset.sum_div]
    refine sum_congr rfl fun j hj => ?_
    rw [edge_symm,upper_edge hj (mem_Ioc.mpr ⟨by omega,(mem_Icc.mp hi).2⟩)]
    norm_num
  have hd : base k r i + (r:ℝ) ≤ 2*mass k r i := by
    rw [mass_formula,if_neg he,if_pos (mem_Icc.mp hi).2]
    have ht : base k r i + (r:ℝ) ≤ degree (k+2*r) (6*r) i := by
      unfold base degree
      have := h.large
      exact_mod_cast (show min i (k-6*r) + r ≤ min i (k+2*r+1-6*r) by omega)
    linarith
  have ha : gain k r * mass k r i ≤ (r:ℝ)/2 := by
    rw [gain,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*(k:ℝ))]
    linarith [mul_le_mul_of_nonneg_left hu hr.le]
  rw [heq]
  linarith [mul_le_mul_of_nonneg_right hd hp.le,mul_le_mul_of_nonneg_right ha hp.le]

end RulerInterval.Blend
#print axioms RulerInterval.Blend.collision
