import Counting.Interval.SoftProfile

noncomputable section
namespace RulerInterval.Soft
open Finset Real
variable {a : ℝ} {n x y : ℕ}

lemma telescope (f : ℕ → ℝ) (n y : ℕ) :
    (∑ x ∈ Icc 1 n, (f x - f (x+y))) =
      ∑ x ∈ Icc 1 y, (f x - f (x+n)) := by
  have shift (n y : ℕ) : (∑ x ∈ Icc 1 n, f (x+y)) =
      (∑ x ∈ Icc 1 (y+n), f x) - ∑ x ∈ Icc 1 y, f x := by
    have step (m : ℕ) (g : ℕ → ℝ) :
        (∑ x ∈ Icc 1 (m+1), g x) = g (m+1) + ∑ x ∈ Icc 1 m, g x := by
      rw [show Icc 1 (m+1) = insert (m+1) (Icc 1 m) by
        ext i; simp only [mem_insert,mem_Icc]; omega, sum_insert (by simp)]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [step,ih,← Nat.add_assoc,step,show n+1+y=y+n+1 by omega]
      ring
  rw [sum_sub_distrib,sum_sub_distrib,shift,shift,Nat.add_comm n y]
  ring

lemma q_bounds (ha : 0 < a) (x : ℕ) : 0 ≤ q a x ∧ q a x ≤ 1 := by
  have := odds_pos ha x
  unfold q
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

lemma row (ha : 0 < a) (hy : 0 < y) (n : ℕ) :
    (∑ x ∈ Icc 1 n, q a x / (1+odds a (x+y))) ≤ H a y := by
  apply le_of_mul_le_mul_right _ (show 0 < 1-exp (-(3*a*y)) from
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))))
  rw [sum_mul]
  apply (sum_le_sum (s:=Icc 1 n) (fun x _ => difference ha x y)).trans
  rw [telescope]
  apply le_trans _ (allowance ha y)
  have h := sum_le_sum (s:=Icc 1 y) (fun x _ =>
    show q a x - q a (x+n) ≤ 1 by linarith [(q_bounds ha x).2,(q_bounds ha (x+n)).1])
  simpa using h

def height (a : ℝ) (n x : ℕ) := if x ∈ Icc 1 n then H a x else (n:ℝ)+1
def price (a : ℝ) (n x : ℕ) := if x ∈ Icc 1 (2*n) then log (1+odds a x) else 0

lemma price_nn (ha : 0 < a) (n x : ℕ) : 0 ≤ price a n x := by
  unfold price
  split
  · exact log_nonneg (by linarith [odds_pos ha x])
  · exact le_rfl

lemma first (ha : 0 < a) (hx : x ∈ Icc 1 n) :
    height a n x * exp (-(4*a*x + price a n x)) = q a x := by
  have hx' : x ∈ Icc 1 (2*n) := by simp only [mem_Icc] at *; omega
  have := odds_pos ha x
  rw [height,if_pos hx,price,if_pos hx',neg_add,exp_add,exp_neg (log _),
    exp_log (by positivity),← mul_assoc,← div_eq_mul_inv]
  rfl

theorem certificate (ha : 0 < a) (n : ℕ) :
    Certificate (2*n) n (4*a) (price a n) (height a n) := by
  refine ⟨by positivity,price_nn ha n,fun _ hx => if_neg hx,?_,?_⟩
  · intro x
    unfold height
    split
    · next hx =>
        have hx' : (1:ℝ) ≤ x := by exact_mod_cast (mem_Icc.mp hx).1
        exact hx'.trans (le_add_of_nonneg_right (by positivity))
    · simp
  intro y
  have step (x : ℕ) (hx : x ∈ Icc 1 n) :
      height a n x * exp (-(4*a*x + price a n x + price a n (x+y))) =
        q a x * exp (-price a n (x+y)) := by
    rw [neg_add,exp_add,← mul_assoc,first ha hx]
  rw [sum_congr rfl step,height]
  split
  · next hy =>
      apply le_trans _ (row ha (mem_Icc.mp hy).1 n)
      apply sum_le_sum
      intro x hx
      have hm : x+y ∈ Icc 1 (2*n) := by simp only [mem_Icc] at *; omega
      have := odds_pos ha (x+y)
      rw [price,if_pos hm,exp_neg,exp_log (by positivity),div_eq_mul_inv]
  · have h := sum_le_sum (s:=Icc 1 n) (fun x _ =>
      (mul_le_of_le_one_right (q_bounds ha x).1
        (exp_le_one_iff.mpr (neg_nonpos.mpr (price_nn ha n (x+y))))).trans (q_bounds ha x).2)
    simp at h
    linarith

end RulerInterval.Soft
#print axioms RulerInterval.Soft.certificate
