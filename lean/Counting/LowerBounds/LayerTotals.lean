import Counting.LowerBounds.LayerMoment

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}
variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w
open Shannon
variable {i j : ℕ}
local notation "T" => Ioc k (k+s)
local notation "R" => Icc (s+1) (k-s)

lemma Profile.exchange (h : Profile k s L B w) (f : ℕ → ℝ) :
    (∑ i ∈ J, M i * f i) =
    ∑ b ∈ B, w b * ∑ i ∈ Icc L b, (∑ j ∈ Icc L b, block b i j)*f i := by
  have he (i : ℕ) : M i = ∑ b ∈ B, w b * ∑ j ∈ J, block b i j := by
    unfold degree edgeMix
    rw [sum_comm]
    simp only [mul_sum]
  simp_rw [he,sum_mul (s:=B)]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [← restrict h hb f,mul_sum]
  simp only [mul_assoc]

lemma Profile.total_mass (h : Profile k s L B w) :
    (∑ i ∈ J, M i) = (∑ b ∈ B, w b * ((b:ℝ)*(b+1)/2)) - L*((L:ℝ)-1) := by
  have ht := h.exchange (fun _ => 1)
  simp only [mul_one] at ht
  rw [ht]
  have he (b) (hb : b ∈ B) :
      (∑ i ∈ Icc L b, ∑ j ∈ Icc L b, block b i j) =
        (b:ℝ)*(b+1)/2 - L*((L:ℝ)-1) := by
    have hh := restrict h hb (fun _ => 1)
    simp only [mul_one] at hh
    exact hh.symm.trans (layer_total h hb)
  rw [sum_congr rfl (fun b hb => congrArg (fun z => w b * z) (he b hb))]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,h.total,one_mul]

lemma Profile.span (h : Profile k s L B w) :
    (∑ i ∈ J, M i * i) ≤ ∑ b ∈ B, w b * moment b := by
  rw [h.exchange (fun i => (i:ℝ))]
  refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (h.nonneg b hb)
  have hs : Icc L b ⊆ Icc 1 b := Icc_subset_Icc_left h.low
  rw [moment,← square_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg (i:ℝ)))
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg i)
  rw [← full_row (hs hi)]
  exact sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => by unfold block; split <;> norm_num)

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.total_mass
#print axioms RulerInterval.Layers.Profile.span
