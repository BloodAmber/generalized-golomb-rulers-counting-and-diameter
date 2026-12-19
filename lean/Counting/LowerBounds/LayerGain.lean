import Counting.LowerBounds.LayerEntropy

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
variable {K : ℕ}

lemma Profile.penalty (h : Profile k s L B w) (hk : k ≤ K) (hu : K ≤ k+s) :
    (∑ i ∈ J, (i:ℝ)*(log K - log (floorDegree k s i))) ≤
      (K:ℝ)*(K+1)/4 + 8*(s:ℝ)^2 := by
  have := h.low
  have := h.narrow
  have := h.pos
  let U := Ioc (k-s) (k+s)
  let f := fun i : ℕ => (i:ℝ)*(log K - log i)
  have hf (i) (hi : i ∈ Icc 1 K) : 0 ≤ f i :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (log_le_log
      (Nat.cast_pos.mpr (mem_Icc.mp hi).1) (Nat.cast_le.mpr (mem_Icc.mp hi).2)))
  apply le_trans (b:=∑ i ∈ J,
    ((if i ∈ Icc 1 K then f i else 0) + (if i ∈ U then 4*(s:ℝ) else 0)))
  · refine sum_le_sum fun i hi => ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    by_cases ht : i ≤ k-s
    · have ha : i ∈ Icc 1 K := mem_Icc.mpr ⟨by omega,by omega⟩
      have hn : i ∉ U := fun he => (not_lt_of_ge ht) (mem_Ioc.mp he).1
      simp [floorDegree,min_eq_left ht,ha,hn,f]
    have hj : i ∈ U := mem_Ioc.mpr ⟨by omega,hu⟩
    rw [if_pos hj,floorDegree,min_eq_right (le_of_not_ge ht)]
    apply le_add_of_nonneg_of_le (by split; exact hf i ‹_›; exact le_rfl)
    have hb : 0 < ((k-s:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    have hp : 0 < (K:ℝ) := Nat.cast_pos.mpr (by omega)
    have hv := log_le_sub_one_of_pos (div_pos hp hb)
    rw [log_div hp.ne' hb.ne'] at hv
    apply le_trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i))
    rw [show (K:ℝ)/((k-s:ℕ):ℝ)-1 = ((K:ℝ)-((k-s:ℕ):ℝ))/((k-s:ℕ):ℝ) by
      rw [sub_div,div_self hb.ne'],← mul_div_assoc,div_le_iff₀ hb]
    have h1 : (i:ℝ) ≤ 2*((k-s:ℕ):ℝ) := by
      exact_mod_cast (show i ≤ 2*(k-s) by omega)
    have h2 : (K:ℝ) ≤ ((k-s:ℕ):ℝ)+2*s := by exact_mod_cast (show K ≤ k-s+2*s by omega)
    nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) i),mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) s)]
  rw [sum_add_distrib,← sum_filter,← sum_filter]
  apply add_le_add
  · exact (sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2)
      (fun i hi _ => hf i hi)).trans (log_loss K)
  · rw [sum_const,nsmul_eq_mul]
    have hj : U.card = 2*s := by unfold U; rw [Nat.card_Ioc]; omega
    have hc : (((J).filter fun i => i ∈ U).card:ℝ) ≤ 2*s := by
      exact_mod_cast (card_le_card (show (J).filter (fun i => i ∈ U) ⊆ U from
        fun _ hi => (mem_filter.mp hi).2)).trans_eq hj
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) s)]

theorem Profile.gain_bound (h : Profile k s L B w) (hk : k ≤ K) (hu : K ≤ k+s) :
    (∑ i ∈ J, M i)*log K - ((K:ℝ)*(K+1)/4 + 8*(s:ℝ)^2) +
      ((k:ℝ)-2*s)*gain k s B w ≤ flowEntropy J M E := by
  apply le_trans _ h.entropy_bound
  apply add_le_add_right
  have he (i) (hi : i ∈ J) :
      M i * log K - M i * log (floorDegree k s i) ≤
        (i:ℝ)*(log K - log (floorDegree k s i)) := by
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_right (h.degree_le i)
    apply sub_nonneg.mpr
    apply log_le_log
    · rw [floorDegree,Nat.cast_pos]
      have := h.pos
      have := h.low
      have := h.narrow
      have := (mem_Icc.mp hi).1
      omega
    rw [floorDegree,Nat.cast_le]
    omega
  have hh := (sum_le_sum he).trans (h.penalty hk hu)
  rw [sum_sub_distrib,← sum_mul] at hh
  linarith

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.gain_bound
