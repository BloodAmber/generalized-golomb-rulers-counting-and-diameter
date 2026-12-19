import Counting.LowerBounds.LayerBinary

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

open Real
def floorDegree (k s i : ℕ) : ℝ := (min i (k-s) : ℕ)

lemma Profile.floor_bound (h : Profile k s L B w) (j : ℕ) :
    E i j * floorDegree k s i ≤ M i := by
  unfold degree edgeMix
  rw [sum_comm (s:=J),sum_mul]
  refine sum_le_sum fun b hb => ?_
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg b hb)
  unfold block
  split
  · next hh =>
      rw [one_mul,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have := h.small
      obtain ⟨hb1,hb2⟩ := h.support b hb
      have hs : Ioc (b-min i (k-s)) b ⊆ (J).filter (fun x => i ≤ b ∧ x ≤ b ∧ b < i+x) := by
        intro x hx
        simp only [mem_Ioc,mem_filter,mem_Icc] at hx ⊢
        omega
      apply Nat.cast_le.mpr
      exact le_trans (by rw [Nat.card_Ioc]; omega) (card_le_card hs)
  rw [zero_mul]
  exact sum_nonneg fun _ _ => by split <;> norm_num

lemma Profile.row (h : Profile k s L B w) (hi : i ∈ J) :
    M i * log (floorDegree k s i) + (if i ∈ R then gain k s B w else 0) ≤
      (∑ j ∈ J, info (E i j)) - info (M i) := by
  have hp := (h.mass hi).1
  have hb : 0 < floorDegree k s i := by
    have := h.pos
    have := h.narrow
    have := h.low
    have := (mem_Icc.mp hi).1
    rw [floorDegree,Nat.cast_pos]
    omega
  split
  · next hr =>
      have he : floorDegree k s i ≤ M i := by
        rw [floorDegree,min_eq_left (mem_Icc.mp hr).2]
        exact h.interior (by have := h.narrow; have := (mem_Icc.mp hr).2; omega)
      conv_rhs => rhs; unfold info
      linarith [h.binary hr,mul_le_mul_of_nonneg_left (log_le_log hb he) hp.le]
  rw [add_zero]
  have ht (j) (_hj : j ∈ J) :
      E i j * (log (floorDegree k s i)-log (M i)) ≤ info (E i j) := by
    rcases (h.range i j).1.eq_or_lt with h0|h0
    · simp [← h0,info]
    have hl := log_le_log (mul_pos h0 hb) (h.floor_bound j)
    rw [log_mul h0.ne' hb.ne'] at hl
    unfold info
    linarith [mul_le_mul_of_nonneg_left hl h0.le]
  have hh := sum_le_sum ht
  rw [← sum_mul] at hh
  change M i * _ ≤ _ at hh
  conv_rhs => rhs; unfold info
  linarith

theorem Profile.entropy_bound (h : Profile k s L B w) :
    (∑ i ∈ J, M i * log (floorDegree k s i)) + ((k:ℝ)-2*s)*gain k s B w ≤
      flowEntropy J M E := by
  have hs : R ⊆ J := by
    have := h.small
    intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  have hh := sum_le_sum (s:=J) fun i hi => h.row hi
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,
    sum_const,nsmul_eq_mul] at hh
  have he : ((R).card:ℝ) = (k:ℝ)-2*s := by
    have := h.narrow
    rw [Nat.card_Icc,show k-s+1-(s+1)=k-2*s by omega,Nat.cast_sub (by omega)]
    push_cast
    rfl
  rwa [he] at hh

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.entropy_bound
