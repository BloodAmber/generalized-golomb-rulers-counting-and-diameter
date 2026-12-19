import Counting.Interval.IntervalUpper

noncomputable section
namespace RulerInterval.Soft
open Finset Real
variable {a : ℝ} {n x y : ℕ}

def H (a : ℝ) (x : ℕ) := (x:ℝ) + exp (-(a*x))/a
def odds (a : ℝ) (x : ℕ) := H a x * exp (-(4*a*x))
def q (a : ℝ) (x : ℕ) := odds a x / (1 + odds a x)

lemma H_pos (ha : 0 < a) (x : ℕ) : 0 < H a x := by unfold H; positivity
lemma odds_pos (ha : 0 < a) (x : ℕ) : 0 < odds a x :=
  mul_pos (H_pos ha x) (exp_pos _)

lemma floor_bound (ha : 0 < a) (x : ℕ) : 1 ≤ a * H a x := by
  rw [H,mul_add,mul_div_cancel₀ _ ha.ne']
  linarith [add_one_le_exp (-(a*x))]

lemma growth (ha : 0 < a) (x y : ℕ) : H a (x+y) ≤ H a x * exp (a*y) := by
  calc
    _ ≤ H a x + y := by
      unfold H
      push_cast
      have h := div_le_div_of_nonneg_right (exp_le_exp.mpr
        (show -(a*((x:ℝ)+y)) ≤ -(a*x) by linarith [show 0 ≤ a*y by positivity])) ha.le
      linarith
    _ ≤ H a x * exp (a*y) := by
      linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (a*y)) (H_pos ha x).le,
        mul_le_mul_of_nonneg_right (floor_bound ha x) (Nat.cast_nonneg (α:=ℝ) y)]

lemma decay (ha : 0 < a) (x y : ℕ) :
    odds a (x+y) ≤ odds a x * exp (-(3*a*y)) := by
  unfold odds
  apply (mul_le_mul_of_nonneg_right (growth ha x y) (exp_pos _).le).trans
  rw [mul_assoc,mul_assoc (H a x),← exp_add,← exp_add]
  push_cast
  exact le_of_eq (by ring_nf)

lemma allowance (ha : 0 < a) (y : ℕ) :
    (y:ℝ) ≤ H a y * (1-exp (-(3*a*y))) := by
  have hp : 0 ≤ a*y := by positivity
  have h : a*y ≤ exp (2*a*y) - exp (-(a*y)) := by
    linarith [add_one_le_exp (2*a*y),exp_le_one_iff.mpr (neg_nonpos.mpr hp)]
  apply le_of_mul_le_mul_left _ ha
  apply le_of_mul_le_mul_right _ (exp_pos (3*a*y))
  rw [← mul_assoc,H,mul_add,mul_div_cancel₀ _ ha.ne',mul_assoc (_ + _),sub_mul,one_mul,
    ← exp_add,neg_add_cancel,exp_zero,mul_sub,add_mul,← exp_add,
    show -(a*y)+3*a*y=2*a*y by ring]
  linarith

lemma difference (ha : 0 < a) (x y : ℕ) :
    q a x / (1+odds a (x+y)) * (1-exp (-(3*a*y))) ≤ q a x - q a (x+y) := by
  have hx := odds_pos ha x
  have := odds_pos ha (x+y)
  unfold q
  field_simp
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [decay ha x y]

end RulerInterval.Soft
#print axioms RulerInterval.Soft.difference
#print axioms RulerInterval.Soft.allowance
