import Counting.Relative.ActivityTail

noncomputable section
namespace RulerInterval.Activity
open Greedy Finset Real Relative Filter
open scoped Classical
variable {K n j : ℕ}

def region (K : ℕ) (s : ℂ) :=
  |s.re| ≤ log K/32 ∧ |s.im| * horizon K ≤ π/3

def term (K : ℕ) (s : ℂ) (j : ℕ) : ℂ :=
  Complex.exp (s * (((j:ℝ) - center K : ℝ) : ℂ))

def series (K : ℕ) (s : ℂ) (S : Finset (Finset ℕ)) : ℂ :=
  ∑ A ∈ S, term K s A.card

variable {s : ℂ}

lemma norm_term : ‖term K s j‖ = weight K s.re j := by
  simp [term,weight,Complex.norm_exp]

lemma phase (hs : |s.im| * horizon K ≤ π/3) (hj : keep K j) :
    weight K s.re j / 2 ≤ (term K s j).re := by
  have hi : |s.im * ((j:ℝ) - center K)| ≤ π/3 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hj (abs_nonneg _)).trans hs
  have hc : 1/2 ≤ cos (s.im * ((j:ℝ) - center K)) := by
    rw [← cos_pi_div_three,← cos_abs (s.im * ((j:ℝ) - center K))]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hi
  simp only [term,Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,zero_add]
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hc (exp_pos _).le

lemma projection (h : Bounds K n) (hs : region K s) (hj : keep K j) :
    exp (-(76*loss K))/2 ≤ (term K s j).re :=
  (div_le_div_of_nonneg_right (range_bound h hs.1 hj).1 (by norm_num : (0:ℝ) ≤ 2)).trans
    (phase hs.2 hj)

lemma half (h : Bounds K n) :
    ((family n).card:ℝ)/2 ≤ (band K (family n)).card := by
  have hh := discarded_mass h (t:=0) (by rw [abs_zero]; linarith [h.logs])
  simp only [weight,zero_mul,exp_zero,sum_const,nsmul_eq_mul,mul_one,discarded,
    card_sdiff (show band K (family n) ⊆ family n from filter_subset _ _),
    Nat.cast_sub (card_le_card (show band K (family n) ⊆ family n from filter_subset _ _))] at hh
  have he : exp (-(392*loss K)) ≤ 1/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (392*loss K),h.large]
  linarith [mul_le_mul_of_nonneg_left he h.count.le]

lemma retained (h : Bounds K n) (hs : region K s) :
    (family n).card * exp (-(76*loss K)) / 4 ≤ ‖series K s (band K (family n))‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [series,Complex.re_sum]
  have ht := sum_le_sum (s:=band K (family n)) (fun A hA =>
    projection h hs (j:=A.card) (mem_filter.mp hA).2)
  rw [sum_const,nsmul_eq_mul] at ht
  apply le_trans _ ht
  linarith [mul_le_mul_of_nonneg_right (half h) (exp_pos (-(76*loss K))).le]

lemma omitted (h : Bounds K n) (hs : region K s) :
    ‖series K s (discarded K n)‖ ≤ (family n).card * exp (-(392*loss K)) := by
  apply (norm_sum_le _ _).trans
  simp only [norm_term]
  exact discarded_mass h hs.1

end RulerInterval.Activity
#print axioms RulerInterval.Activity.retained
#print axioms RulerInterval.Activity.omitted
