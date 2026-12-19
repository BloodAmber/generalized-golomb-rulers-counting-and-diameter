import Probability.Pairs.PairOccupancy

noncomputable section
namespace RulerInterval.Pairs
open Real Filter Finset
variable {s c : ℝ}

lemma predict_power (d m k : ℕ) (s : ℝ) :
    predict d (fun j => s^j) m k = s^k*(1-(1-s)/d)^m := by
  induction m generalizing k with
  | zero => simp [predict]
  | succ m ih =>
    rw [predict,ih,ih,pow_succ s,pow_succ]
    ring

lemma exp_close {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp x-exp y| ≤ |x-y| := by
  have h (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ a) : exp a-exp b ≤ a-b := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add,sub_add_cancel] at hh
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr hb) (exp_le_one_iff.mpr ha)]
  rcases le_total y x with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h')),abs_of_nonneg (sub_nonneg.mpr h')]
    exact h x y hx h'
  · rw [abs_sub_comm,abs_sub_comm x]
    rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h')),abs_of_nonneg (sub_nonneg.mpr h')]
    exact h y x hy h'

lemma pow_exp {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (m : ℕ) :
    |(1-x)^m - exp (-(m:ℝ)*x)| ≤ m*x^2 := by
  have he : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have ht : |1-x-exp (-x)| ≤ x^2 := by
    rw [abs_le]
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp x) (exp_pos (-x)).le
    rw [← exp_add,add_neg_cancel,exp_zero] at hh
    constructor <;> nlinarith [add_one_le_exp (-x)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,show -((m:ℝ)+1)*x = -(m:ℝ)*x + -x by ring,exp_add]
    refine (abs_sub_le _ (exp (-(m:ℝ)*x)*(1-x)) _).trans ?_
    rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hx'),
      abs_of_pos (exp_pos _)]
    have hh := exp_le_one_iff.mpr (show -(m:ℝ)*x ≤ 0 by
      rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
    linarith [mul_le_of_le_one_right (abs_nonneg ((1-x)^m - exp (-(m:ℝ)*x)))
      (show 1-x ≤ 1 by linarith),mul_le_of_le_one_left (abs_nonneg (1-x-exp (-x))) hh]

lemma row_power (hc : 0 < c) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (m d : ℕ) (hd : 0 < d) :
    |(d:ℝ)*(1-(1-s)/d)^m - d*exp (-c*(1-s))| ≤
      c + 2*|(m:ℝ)-c*d| := by
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by positivity
  have ht : 0 ≤ 1-s := by linarith [hs.2]
  have hu : 1-s ≤ 1 := by linarith [hs.1]
  let x := (1-s)/d
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := (div_le_one hp).mpr (hu.trans hd1)
  have h1 := mul_le_mul_of_nonneg_left (pow_exp hx hx1 m) hp.le
  have h2 := mul_le_mul_of_nonneg_left (exp_close
    (show -(m:ℝ)*x ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by simp) hx)
    (show -c*(1-s) ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)) hp.le
  have he : (d:ℝ)*|-(m:ℝ)*x - -c*(1-s)| = |(m:ℝ)-c*d| *(1-s) := by
    rw [show (d:ℝ)*|-(m:ℝ)*x - -c*(1-s)| = |(d:ℝ)*(-(m:ℝ)*x - -c*(1-s))| by rw [abs_mul,abs_of_pos hp]]
    rw [show |(m:ℝ)-c*d| *(1-s) = |((m:ℝ)-c*d)*(1-s)| by rw [abs_mul,abs_of_nonneg ht]]
    rw [abs_eq_abs]
    right
    unfold x
    field_simp
    ring
  rw [he] at h2
  have hh : (d:ℝ)*(m*x^2) ≤ c+|(m:ℝ)-c*d| := by
    have hsq : (1-s)^2 ≤ 1 := by nlinarith
    unfold x
    rw [show (d:ℝ)*(m*((1-s)/d)^2) = m*(1-s)^2/d by field_simp; ring]
    rw [div_le_iff₀ hp]
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) m) hsq,
      le_abs_self ((m:ℝ)-c*d),le_mul_of_one_le_right (abs_nonneg ((m:ℝ)-c*d)) hd1]
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (exp (-(m:ℝ)*x)) _) hp.le).trans ?_
  rw [mul_add]
  unfold x at *
  linarith [mul_le_of_le_one_right (abs_nonneg ((m:ℝ)-c*d)) hu]

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.predict_power
#print axioms RulerInterval.Pairs.row_power
