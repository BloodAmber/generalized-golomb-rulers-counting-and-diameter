import Counting.Interval.SoftRows

noncomputable section
namespace RulerInterval.MarkTilt
open Finset Real Soft
variable {a t : ℝ} {n x y K : ℕ}

def scaled (a t : ℝ) (x : ℕ) := exp t * odds a x
def fraction (a t : ℝ) (x : ℕ) := scaled a t x / (1 + scaled a t x)
def fee (a t : ℝ) (n x : ℕ) := if x ∈ Icc 1 (2*n) then log (1+scaled a t x) else 0

lemma pos (ha : 0 < a) (t : ℝ) (x : ℕ) : 0 < scaled a t x :=
  mul_pos (exp_pos _) (odds_pos ha x)

lemma bounds (ha : 0 < a) (t : ℝ) (x : ℕ) :
    0 ≤ fraction a t x ∧ fraction a t x ≤ 1 := by
  have := pos ha t x
  unfold fraction
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

lemma nn (ha : 0 < a) (t : ℝ) (n x : ℕ) : 0 ≤ fee a t n x := by
  unfold fee
  split
  · exact log_nonneg (by linarith [pos ha t x])
  · exact le_rfl

lemma difference (ha : 0 < a) (t : ℝ) (x y : ℕ) :
    fraction a t x / (1+scaled a t (x+y)) * (1-exp (-(3*a*y))) ≤
      fraction a t x - fraction a t (x+y) := by
  have hx := pos ha t x
  have := pos ha t (x+y)
  have hd : scaled a t (x+y) ≤ scaled a t x * exp (-(3*a*y)) := by
    unfold scaled
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay ha x y) (exp_pos _).le
  unfold fraction
  field_simp
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

lemma first (ha : 0 < a) (t : ℝ) (hx : x ∈ Icc 1 n) :
    Soft.height a n x * exp (t-(4*a*x + fee a t n x)) = fraction a t x := by
  have hx' : x ∈ Icc 1 (2*n) := by simp only [mem_Icc] at *; omega
  have := pos ha t x
  rw [Soft.height,if_pos hx,fee,if_pos hx',sub_add_eq_sub_sub,exp_sub,exp_log (by positivity),
    ← mul_div_assoc,fraction,scaled,odds,sub_eq_add_neg,exp_add]
  ring

theorem row (ha : 0 < a) (t : ℝ) (n y : ℕ) :
    (∑ x ∈ Icc 1 n, Soft.height a n x * exp (t-(4*a*x+fee a t n x+fee a t n (x+y)))) ≤
      Soft.height a n y := by
  have step (x : ℕ) (hx : x ∈ Icc 1 n) :
      Soft.height a n x * exp (t-(4*a*x+fee a t n x+fee a t n (x+y))) =
        fraction a t x * exp (-fee a t n (x+y)) := by
    rw [sub_add_eq_sub_sub,sub_eq_add_neg (t-_),exp_add,← mul_assoc,first ha t hx]
  rw [sum_congr rfl step,Soft.height]
  split
  · next hy =>
      have hp : 0 < y := (mem_Icc.mp hy).1
      apply le_of_mul_le_mul_right _ (show 0 < 1-exp (-(3*a*y)) from
        sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))))
      rw [sum_mul]
      apply le_trans _ (allowance ha y)
      apply le_trans (b:=∑ x ∈ Icc 1 n, (fraction a t x - fraction a t (x+y)))
      · refine sum_le_sum fun x hx => ?_
        have hm : x+y ∈ Icc 1 (2*n) := by simp only [mem_Icc] at *; omega
        have := pos ha t (x+y)
        rw [fee,if_pos hm,exp_neg,exp_log (by positivity),← div_eq_mul_inv]
        exact difference ha t x y
      rw [telescope]
      have h := sum_le_sum (s:=Icc 1 y) (fun x _ =>
        show fraction a t x - fraction a t (x+n) ≤ 1 by
          linarith [(bounds ha t x).2,(bounds ha t (x+n)).1])
      simpa using h
  · have h := sum_le_sum (s:=Icc 1 n) (fun x _ =>
      (mul_le_of_le_one_right (bounds ha t x).1
        (exp_le_one_iff.mpr (neg_nonpos.mpr (nn ha t n (x+y))))).trans (bounds ha t x).2)
    simp at h
    linarith

end RulerInterval.MarkTilt
#print axioms RulerInterval.MarkTilt.row
