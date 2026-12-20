import Counting.Interval.CriticalCost
import Counting.LowerBounds.GapCeiling

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

open Deletion
lemma Control.weight (h : Control f r K) :
    (∑ i ∈ Icc 1 K, (f i:ℝ)*(K-i:ℝ)) ≤
      factor r K*((K:ℝ)^3-K)/6+3*(unit 2 K)^2*K := by
  let D := fun i : ℕ => if i < threshold K then 3*unit 2 K*K else 0
  have hx : 0 ≤ unit 2 K := (Nat.cast_nonneg _).trans h.cut
  have hs : (∑ i ∈ Icc 1 K, D i) ≤ 3*(unit 2 K)^2*K := by
    unfold D
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have ht : ((Icc 1 K).filter fun i => i < threshold K) ⊆ range (threshold K) :=
      fun i hi => mem_range.mpr (mem_filter.mp hi).2
    have hj := card_le_card ht
    rw [card_range] at hj
    linarith only [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans h.cut)
      (show 0 ≤ 3*unit 2 K*K by positivity)]
  have hh (i) (hi : i ∈ Icc 1 K) :
      (f i:ℝ)*(K-i:ℝ) ≤ factor r K*((K:ℝ)*i-(i:ℝ)^2)+D i := by
    have hl : (i:ℝ) ≤ K := Nat.cast_le.mpr (mem_Icc.mp hi).2
    rw [show (K:ℝ)*i-(i:ℝ)^2 = i*((K:ℝ)-i) by ring,← mul_assoc]
    unfold D
    split
    next he =>
      have hn := h.sign
      exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (sub_nonneg.mpr hl))
        (mul_le_mul (h.low i he) (sub_le_self _ (Nat.cast_nonneg _)) (sub_nonneg.mpr hl) (by positivity))
    next he =>
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (h.mid i (by omega) (mem_Icc.mp hi).2) (sub_nonneg.mpr hl)
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,linear_sum,square_sum]
  linarith only [hs]

lemma Control.ceiling (h : Control f r K) (hk : 1 ≤ (K:ℝ)) (hl : 0 < log K)
    (hn : (n:ℝ) ≤ ((K:ℝ)+1)^3/3) {A : Finset ℕ} (ha : A ∈ sets n f) :
    (A.card:ℝ) ≤ (K:ℝ)^2/2+r/6*(K*unit 2 K)+3*(unit 2 K)^2+4*K := by
  have hp : 0 < (K:ℝ) := by linarith
  have hg : (A.card:ℝ) ≤ gaps A+1 := by
    exact_mod_cast (show A.card ≤ gaps A+1 by unfold gaps; omega)
  have he : factor r K*(K:ℝ)^3/6 = (K:ℝ)^3/6+r/6*K*(K*unit 2 K) := by
    unfold factor unit
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hp
  linarith only [gap_cost (K:=K) ha,h.weight,hn,mul_le_mul_of_nonneg_left hg hp.le,
    he,mul_nonneg h.sign hp.le,hk,mul_le_mul_of_nonneg_left hk hp.le]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.Control.ceiling
