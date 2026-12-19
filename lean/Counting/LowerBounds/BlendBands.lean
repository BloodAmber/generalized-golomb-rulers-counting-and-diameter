import Counting.LowerBounds.BlendShannon

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

local notation "D" => letters k r
open Shannon

def bonus (k r i : ℕ) := if i ∈ Icc (6*r) (k-6*r) then 2*(r:ℝ)*log 2 else 0

lemma bands (h : Size k r) (hi : i ∈ D) (hu : i ≤ k) :
    bonus k r i ≤ ∑ j ∈ D, info (edge k r i j) := by
  have hn (j : ℕ) : 0 ≤ info (edge k r i j) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (edge_range ..).1
      (log_nonpos (edge_range ..).1 (edge_range ..).2))
  unfold bonus
  split
  · next hh =>
      obtain ⟨hl,hb⟩ := mem_Icc.mp hh
      have := h.large
      let A := Ioc k (k+2*r)
      let B := Ioc (k-i) (k+2*r-i)
      have hd : Disjoint A B := by
        rw [disjoint_left]
        simp only [A,B,mem_Ioc]
        intros; omega
      have hs : A ∪ B ⊆ D := by
        intro j hj
        simp only [mem_union,A,B,mem_Ioc,letters,mem_Icc] at hj ⊢
        omega
      have he (j : ℕ) (hj : j ∈ A ∪ B) : edge k r i j = 1/2 := by
        rcases mem_union.mp hj with ha|ha
        · exact upper_edge hi ha
        obtain ⟨hx,hy⟩ := mem_Ioc.mp ha
        simp [edge,block,hu,show j ≤ k by omega,show k < i+j by omega,
          show ¬k+2*r < i+j by omega]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => hn j))
      rw [sum_congr rfl (fun j hj => congrArg info (he j hj)),sum_const,
        card_union_of_disjoint hd,show A.card = 2*r by simp [A],
        show B.card = 2*r by unfold B; rw [Nat.card_Ioc]; omega,nsmul_eq_mul]
      unfold info
      rw [log_div one_ne_zero (by norm_num),log_one]
      push_cast
      exact le_of_eq (by ring)
  · exact sum_nonneg fun j _ => hn j

lemma bonus_sum (h : Size k r) :
    2*(r:ℝ)*(k-12*(r:ℝ))*log 2 ≤ ∑ i ∈ D, bonus k r i := by
  have := h.large
  have hs : Icc (6*r) (k-6*r) ⊆ D := by
    intro i hi
    simp only [letters,mem_Icc] at *
    omega
  unfold bonus
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,nsmul_eq_mul,
    Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_sub (by omega)]
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end RulerInterval.Blend
#print axioms RulerInterval.Blend.bands
#print axioms RulerInterval.Blend.bonus_sum
