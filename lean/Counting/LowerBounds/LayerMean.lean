import Counting.LowerBounds.LayerWindowTail

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}
variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w
open Shannon Real RulerScaling WordMass
variable {i : ℕ} {W : ℕ → List ℕ → ℝ} {t : ℝ}

open Superlinear

lemma Profile.mean (h : Profile k s L B w) (a : ℕ) :
    (∑ i ∈ J, M i * startMean J P a i) =
      pairs J E a + ∑ j ∈ J, triplesAt J E P a j := by
  have he (i j : ℕ) : E i j = E j i := by
    unfold edgeMix
    refine sum_congr rfl fun b _ => ?_
    simp only [block,Nat.add_comm i j,and_left_comm]
  have hf (i) (hi : i ∈ J) (j : ℕ) : M i * P i j = E i j :=
    mul_div_cancel₀ _ (h.mass hi).1.ne'
  unfold triplesAt pairs
  rw [sum_comm (s:=J) (f:=fun j i => ∑ l ∈ J, if i+j+l=a then E j i * P j l else 0),
    ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [startMean,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_assoc,hf i hi,lastMean]
  simp only [score,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_add,
    mul_ite,mul_zero,mul_one,sum_add_distrib]
  have ht : (∑ l ∈ J, if i+j=a then P j l else 0) =
      if i+j=a then 1 else 0 := by split <;> simp_all only [if_true,if_false,sum_const_zero,h.stochastic hj]
  rw [ht,mul_ite,mul_one,mul_zero,mul_sum]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [mul_ite,mul_zero,he i j]

lemma Profile.short_budget (h : Profile k s L B w) {c : ℝ} (hc : 0 ≤ c)
    (hi : ∀ x ∈ g, x ∈ J) (hv : ∀ i ∈ J, (g.count i:ℝ) ≤ c*M i) (a : ℕ) :
    (g.map (startMean J P a)).sum ≤ c*((a:ℝ)-singles J E a) := by
  rw [by_count g hi]
  apply le_trans (b:=c*(∑ i ∈ J, M i * startMean J P a i))
  · rw [mul_sum]
    refine sum_le_sum fun i hii => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hv i hii) (start_nn h a hii)
  rw [h.mean]
  exact mul_le_mul_of_nonneg_left (by linarith [h.short a]) hc

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.short_budget
