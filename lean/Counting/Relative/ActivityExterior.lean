import Counting.Relative.ActivityLaw

noncomputable section
namespace RulerInterval.Activity
open Greedy Finset Real Relative Filter
open scoped Classical
variable {K n j : ℕ}

theorem exterior (h : Bounds K n) {s : ℂ} (hr : 0 ≤ s.re)
    (hi : |s.im| * horizon K ≤ π/3) : series K s (family n) ≠ 0 := by
  let S := family n
  let T := band K S
  let E := discarded K n
  let r := exp (s.re * (-(horizon K:ℝ)))
  have hr' : 0 < r := exp_pos _
  have hp : 0 < (S.card:ℝ) := h.count
  have small : (E.card:ℝ) < S.card/4 := by
    have hh := discarded_mass h (t:=0) (by rw [abs_zero]; linarith [h.logs])
    simp only [weight,zero_mul,exp_zero,sum_const,nsmul_eq_mul,mul_one] at hh
    have he : exp (-(392*loss K)) < 1/4 := by
      rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
      linarith [add_one_le_exp (392*loss K),h.large]
    exact hh.trans_lt (by linarith [mul_lt_mul_of_pos_left he hp])
  have low : (S.card:ℝ)/4*r ≤ (series K s T).re := by
    rw [series,Complex.re_sum]
    have hg (A : Finset ℕ) (ha : A ∈ T) : r/2 ≤ (term K s A.card).re := by
      have hk : keep K A.card := (mem_filter.mp ha).2
      apply le_trans _ (phase hi hk)
      exact div_le_div_of_nonneg_right
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp hk).1 hr)) (by norm_num)
    apply le_trans _ (sum_le_sum hg)
    rw [sum_const,nsmul_eq_mul]
    have ht : (S.card:ℝ)/2 ≤ T.card := half h
    linarith [mul_le_mul_of_nonneg_right ht hr'.le]
  have high : ‖series K s E‖ < (S.card:ℝ)/4*r := by
    apply lt_of_le_of_lt (norm_sum_le _ _)
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right small hr')
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun A ha => ?_
    obtain ⟨hm,hb⟩ := mem_sdiff.mp ha
    have hk : ¬ keep K A.card := fun he => hb (mem_filter.mpr ⟨hm,he⟩)
    rw [norm_term,weight]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hr
    unfold keep at hk
    rcases lt_abs.mp (lt_of_not_ge hk) with hu|hu <;> linarith [h.high A hm]
  intro hz
  have he : series K s E + series K s T = 0 :=
    (split (K:=K) (s:=s) S T (filter_subset _ _)).trans hz
  have eq := congrArg Complex.re he
  rw [Complex.add_re,Complex.zero_re] at eq
  linarith [(abs_le.mp (Complex.abs_re_le_norm (series K s E))).1]

theorem zero_free : ∀ᶠ n : ℕ in atTop,
    let K := layer 1 n
    ∀ s : ℂ, -(log K/32) ≤ s.re → |s.im| * horizon K ≤ π/3 →
      polynomial (family n) (Complex.exp s) ≠ 0 := by
  filter_upwards [ready,sector] with n h he
  intro K s hr hi
  rcases le_total 0 s.re with hp|hp
  · have ht := exterior h hp hi
    rw [rotate] at ht
    exact right_ne_zero_of_mul ht
  exact (he s ⟨abs_le.mpr ⟨hr,by linarith⟩,hi⟩).1

end RulerInterval.Activity
#check RulerInterval.Activity.zero_free
#print axioms RulerInterval.Activity.zero_free
