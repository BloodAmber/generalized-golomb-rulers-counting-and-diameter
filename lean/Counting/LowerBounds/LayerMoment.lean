import Counting.LowerBounds.LayerGain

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

variable {b : ℕ}
local notation "F" => Icc 1 b
local notation "C" => Icc L b
local notation "U" => Icc 1 (L-1)

lemma full_row (hi : i ∈ F) : ∑ j ∈ F, block b i j = (i:ℝ) := by
  unfold block
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [show (F).filter (fun j => i ≤ b ∧ j ≤ b ∧ b < i+j) = Ioc (b-i) b by
    ext j; simp only [mem_filter,mem_Icc,mem_Ioc] at *; omega,Nat.card_Ioc]
  congr 1
  have := (mem_Icc.mp hi).2
  omega

lemma restrict (h : Profile k s L B w) (hb : b ∈ B) (f : ℕ → ℝ) :
    (∑ i ∈ J, (∑ j ∈ J, block b i j)*f i) =
    ∑ i ∈ C, (∑ j ∈ C, block b i j)*f i := by
  have hs : C ⊆ J := Icc_subset_Icc_right (h.support b hb).2
  have he (i : ℕ) : ∑ j ∈ J, block b i j = ∑ j ∈ C, block b i j := by
    symm
    apply sum_subset hs
    intro j hj hn
    simp only [mem_Icc] at hj hn
    simp [block,show ¬ j ≤ b by omega]
  simp_rw [he]
  symm
  apply sum_subset hs
  intro i hi hn
  simp only [mem_Icc] at hi hn
  simp [block,show ¬ i ≤ b by omega]

lemma layer_total (h : Profile k s L B w) (hb : b ∈ B) :
    (∑ i ∈ J, ∑ j ∈ J, block b i j) =
      (b:ℝ)*(b+1)/2 - L*((L:ℝ)-1) := by
  have hl := h.low
  have := h.narrow
  have := h.small
  have := (h.support b hb).1
  have hr := restrict h hb (fun _ => 1)
  simp only [mul_one] at hr
  rw [hr]
  have hs : U ⊆ F := Icc_subset_Icc_right (by omega)
  have hc : C ⊆ F := Icc_subset_Icc_left hl
  have hd : Disjoint U C := by simp only [disjoint_left,mem_Icc]; intros; omega
  have he : U ∪ C = F := by ext; simp only [mem_union,mem_Icc]; omega
  have split_sum (f : ℕ → ℝ) :
      (∑ i ∈ F, f i) = (∑ i ∈ U, f i) + ∑ i ∈ C, f i := by
    rw [← he,sum_union hd]
  have hsmall (i : ℕ) (hi : i ∈ U) : ∑ j ∈ C, block b i j = (i:ℝ) := by
    rw [← full_row (hs hi)]
    apply sum_subset hc
    intro j hj hn
    simp only [mem_Icc] at hj hn hi
    simp [block,show ¬b < i+j by omega]
  have hx : (∑ i ∈ C, ∑ j ∈ U, block b i j) = ∑ j ∈ U, (j:ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    rw [← hsmall j hj]
    refine sum_congr rfl fun i _ => ?_
    simp only [block,Nat.add_comm i j,and_left_comm]
  have ht := sum_congr (s₁:=C) rfl (fun i hi => full_row (hc hi))
  simp_rw [split_sum (fun j => block b _ j)] at ht
  rw [sum_add_distrib,hx] at ht
  have hf := split_sum (fun i => (i:ℝ))
  rw [linear_sum,linear_sum,Nat.cast_sub hl,Nat.cast_one] at hf
  rw [linear_sum,Nat.cast_sub hl,Nat.cast_one] at ht
  linarith

end RulerInterval.Layers
#print axioms RulerInterval.Layers.layer_total
