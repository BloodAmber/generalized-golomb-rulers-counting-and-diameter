import Counting.LowerBounds.LayerExposure
import Probability.Concentration.VisitTail

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}

variable {d : ℕ → ℝ}

lemma fee_nonneg (hd : 0 < d y) (hu : d y ≤ (k:ℝ)+s) (a : ℕ) :
    0 ≤ fee d k s a y := by
  have h := one_div_le_one_div_of_le hd hu
  have ht : 0 < 1/d y := by positivity
  unfold fee
  split_ifs <;> linarith [show (4:ℝ)/d y = 4*(1/d y) by ring,
    show (2:ℝ)/d y = 2*(1/d y) by ring]

lemma fee_sum (hI : ∀ x ∈ I, 1 ≤ x ∧ x ≤ k+s)
    (hd : ∀ y ∈ I, 0 < d y ∧ d y ≤ (k:ℝ)+s) (a : ℕ) :
    (∑ y ∈ I, d y * fee d k s a y) ≤ 2*((k:ℝ)+s) + 4*s -
      (if a ≤ 2*k+6*s then (∑ y ∈ I.filter (fun y => y+s ≤ k), d y)/((k:ℝ)+s) else 0) := by
  have hc : (I.card:ℝ) ≤ (k:ℝ)+s := by
    have hh := card_le_card (show I ⊆ Icc 1 (k+s) from fun i hi => mem_Icc.mpr (hI i hi))
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
    exact_mod_cast hh
  have ht : ((I.filter (fun i => ¬i+s ≤ k)).card:ℝ) ≤ 2*s := by
    have hh := card_le_card (show I.filter (fun i => ¬i+s ≤ k) ⊆ Ioc (k-s) (k+s) by
      intro i hi
      obtain ⟨hi,hj⟩ := mem_filter.mp hi
      have := hI i hi
      rw [mem_Ioc]
      omega)
    rw [Nat.card_Ioc] at hh
    exact_mod_cast (show (I.filter (fun i => ¬i+s ≤ k)).card ≤ 2*s by omega)
  have he (i) (hi : i ∈ I) :
      d i * fee d k s a i = 2 + (if ¬i+s ≤ k then 2 else 0) -
        (if i+s ≤ k then d i * (if a ≤ 2*k+6*s then 1/((k:ℝ)+s) else 0) else 0) := by
    unfold fee
    have hp := (hd i hi).1
    by_cases h : i+s ≤ k
    · simp only [h,not_true_eq_false,if_false,if_true,mul_sub,mul_div_cancel₀ _ hp.ne']
      ring
    simp [h,mul_div_cancel₀ _ hp.ne']
    norm_num
  rw [sum_congr rfl he,sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← sum_mul]
  split <;> simp only [mul_one_div,mul_zero] <;> linarith

lemma word_fee {L : ℕ} {c : ℝ}
    (hd : ∀ y ∈ I, 0 < d y ∧ d y ≤ (k:ℝ)+s)
    (hi : ∀ x ∈ g, x ∈ I) (hv : ∀ i ∈ I, (g.count i:ℝ) ≤ c*d i)
    (he : I = Icc L (k+s)) (a : ℕ) :
    (g.map (fee d k s a)).sum ≤ c * (∑ y ∈ I, d y * fee d k s a y) := by
  subst I
  rw [by_count g hi,mul_sum]
  refine sum_le_sum fun i hii => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv i hii) (fee_nonneg (hd i hii).1 (hd i hii).2 a)

end RulerInterval.Layers
#print axioms RulerInterval.Layers.fee_sum
