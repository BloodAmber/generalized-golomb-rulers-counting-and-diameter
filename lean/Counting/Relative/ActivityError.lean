import Counting.Relative.ActivityPhase

noncomputable section
namespace RulerInterval.Activity
open Greedy Finset Real Relative Filter
open scoped Classical
variable {K n j : ℕ}

variable {s : ℂ}

lemma excess (h : Bounds K n) (hs : region K s) :
    ‖series K s (band K (relaxed K n) \ band K (family n))‖ ≤
      (family n).card * exp (-(164*loss K)) := by
  let E := band K (relaxed K n) \ band K (family n)
  have he : E ⊆ relaxed K n \ family n := by
    intro A ha
    obtain ⟨hb,hc⟩ := mem_sdiff.mp ha
    obtain ⟨hm,hk⟩ := mem_filter.mp hb
    exact mem_sdiff.mpr ⟨hm,fun hf => hc (mem_filter.mpr ⟨hf,hk⟩)⟩
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _A ∈ E, exp (76*loss K))
  · refine sum_le_sum fun A ha => ?_
    rw [norm_term]
    exact (range_bound h hs.1 (mem_filter.mp (mem_sdiff.mp ha).1).2).2
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card he)).trans h.extra)
    (exp_pos _).le).trans
  rw [mul_assoc,← exp_add,show -(240*loss K) + 76*loss K = -(164*loss K) by ring]

lemma split (S T : Finset (Finset ℕ)) (h : T ⊆ S) :
    series K s (S \ T) + series K s T = series K s S :=
  sum_sdiff h

theorem estimate (h : Bounds K n) (hs : region K s) :
    series K s (family n) ≠ 0 ∧
    ‖series K s (band K (relaxed K n)) - series K s (family n)‖ ≤
      exp (-(80*loss K)) * ‖series K s (family n)‖ := by
  let S := family n
  let T := band K S
  let U := band K (relaxed K n)
  have ht : T ⊆ S := filter_subset _ _
  have hu : T ⊆ U := filter_subset_filter _ h.sub
  have ho : ‖series K s (S \ T)‖ ≤ (S.card:ℝ) * exp (-(164*loss K)) := by
    apply (omitted h hs).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [exp_le_exp]
    linarith [h.large]
  have hp : 0 < (S.card:ℝ) := h.count
  have small : 16 * exp (-(164*loss K)) ≤ exp (-(80*loss K))*exp (-(76*loss K)) := by
    rw [← exp_add]
    apply (mul_le_mul_of_nonneg_right
      (show 16 ≤ exp (8*loss K) by linarith [add_one_le_exp (8*loss K),h.large])
      (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  have lower : (S.card:ℝ)*exp (-(76*loss K))/8 ≤ ‖series K s S‖ := by
    have hh : ‖series K s T‖ ≤ ‖series K s S‖ + ‖series K s (S \ T)‖ := by
      rw [← eq_sub_of_add_eq' (split (K:=K) (s:=s) S T ht) |>.symm]
      exact norm_sub_le _ _
    have h1 := small.trans (mul_le_of_le_one_left (exp_pos _).le
      (exp_le_one_iff.mpr (by linarith [h.large])))
    have hr : (S.card:ℝ)*exp (-(76*loss K))/4 ≤ ‖series K s T‖ := retained h hs
    linarith [mul_le_mul_of_nonneg_left h1 hp.le, mul_pos hp (exp_pos (-(76*loss K)))]
  refine ⟨norm_pos_iff.mp (lt_of_lt_of_le (by positivity) lower),?_⟩
  have eq : series K s U - series K s S = series K s (U \ T) - series K s (S \ T) := by
    rw [← split U T hu,← split S T ht,add_sub_add_right_eq_sub]
  change ‖series K s U - series K s S‖ ≤ _
  rw [eq]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (excess h hs) ho).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left lower (exp_pos _).le)
  change (S.card:ℝ)*_ + _ ≤ _
  linarith [mul_le_mul_of_nonneg_left small hp.le]

end RulerInterval.Activity
#print axioms RulerInterval.Activity.estimate
