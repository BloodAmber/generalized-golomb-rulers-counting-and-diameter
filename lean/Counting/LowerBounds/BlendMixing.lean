import Counting.LowerBounds.BlendKernel

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}
local notation "D" => letters k r
local notation "P" => prob k r
local notation "d" => mass k r

lemma nn (h : Size k r) (hi : i ∈ D) (j : ℕ) : 0 ≤ P i j :=
  div_nonneg (edge_range ..).1 (positive h hi).le

lemma balance (h : Size k r) (hi : i ∈ D) (hj : j ∈ D) :
    d i * P i j = d j * P j i := by
  rw [flux h hi,flux h hj,edge_symm]

lemma minor (h : Size k r) (hi : i ∈ D) (hj : j ∈ D) (ha : k+2*r < i+j) :
    1/(2*d i) ≤ P i j := by
  have hp := positive h hi
  have he : 1/2 ≤ edge k r i j := by
    have hb : block (k+2*r) i j = 1 := if_pos ⟨(mem_Icc.mp hi).2,(mem_Icc.mp hj).2,ha⟩
    rw [edge,hb]
    unfold block
    split <;> norm_num
  rw [prob,show 1/(2*d i) = (1/2)/d i by ring]
  exact div_le_div_of_nonneg_right he hp.le

theorem two_step (h : Size k r) (hi : i ∈ D) (hj : j ∈ D) :
    d j / (4*(k:ℝ)^2) ≤ ∑ y ∈ D, P i y * P y j := by
  let S := Icc (max (6*r) (max (k+2*r+1-i) (k+2*r+1-j))) (k+2*r)
  have hs : S ⊆ D := by
    intro y hy
    simp only [S,letters,mem_Icc] at hy ⊢
    omega
  have hc : S.card = min (min i j) (k+2*r+1-6*r) := by
    unfold S
    rw [Nat.card_Icc]
    omega
  have hk := h.large
  have hr := h.pos
  have hu {x} (hx : x ∈ D) : d x ≤ ((k+2*r+1-6*r:ℕ):ℝ) := by
    rw [mass_formula,if_pos (mem_Icc.mp hx).2]
    have ha : (degree k (6*r) x:ℝ) ≤ ((k+2*r+1-6*r:ℕ):ℝ) := by
      rw [Nat.cast_le,degree]; omega
    have hb : (degree (k+2*r) (6*r) x:ℝ) ≤ ((k+2*r+1-6*r:ℕ):ℝ) :=
      Nat.cast_le.mpr (min_le_right _ _)
    split <;> linarith [Nat.cast_nonneg (α:=ℝ) (k+2*r+1-6*r)]
  have hp := positive h hi
  have hq := positive h hj
  have hK : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm : d i * d j ≤ S.card * (k:ℝ) := by
    have hv : min (d i) (d j) ≤ S.card := by
      rw [hc,Nat.cast_min,Nat.cast_min]
      exact le_min (min_le_min (mass_bounds h hi).2.1 (mass_bounds h hj).2.1)
        ((min_le_left _ _).trans (hu hi))
    rcases le_total (d i) (d j) with he|he
    · rw [min_eq_left he] at hv
      exact mul_le_mul hv (mass_bounds h hj).2.2 hq.le (by positivity)
    rw [min_eq_right he] at hv
    rw [mul_comm]
    exact mul_le_mul hv (mass_bounds h hi).2.2 hp.le (by positivity)
  calc
    _ ≤ ∑ _y ∈ S, 1/(2*d i)*(1/(2*(k:ℝ))) := by
      rw [sum_const,nsmul_eq_mul]
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hm hK.le]
    _ ≤ ∑ y ∈ S, P i y * P y j := by
      refine sum_le_sum fun y hy => ?_
      have hym := hs hy
      simp only [S,mem_Icc] at hy
      apply mul_le_mul (minor h hi hym (by omega)) _ (by positivity) (nn h hi y)
      exact (one_div_le_one_div_of_le (by have := positive h hym; positivity)
        (mul_le_mul_of_nonneg_left (mass_bounds h hym).2.2 (by norm_num : (0:ℝ) ≤ 2))).trans
          (minor h hym hj (by omega))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun y hy _ => mul_nonneg (nn h hi _) (nn h hy _))

end RulerInterval.Blend
#print axioms RulerInterval.Blend.two_step
