import Counting.Complements.StableVoid

namespace ComplementPairs.Stage.Threshold
open Polynomial Adjacency Finset Greedy Real
noncomputable section

def pg (P : Multiset ℝ) : ℝ[X] :=
  (P.map fun p : ℝ => C (1-p) + C p*X).prod

def probs (P : Multiset ℝ) := ∀ p ∈ P, 0 ≤ p ∧ p ≤ 1

lemma cons_pg (p : ℝ) (P : Multiset ℝ) :
    pg (p ::ₘ P) = (C (1-p)+C p*X)*pg P := by simp [pg]

lemma pg_add (P Q : Multiset ℝ) : pg (P+Q) = pg P * pg Q := by simp [pg]

lemma pg_eval (P : Multiset ℝ) (x : ℝ) : (pg P).eval x = gen P x := by
  induction P using Multiset.induction_on with
  | empty => simp [pg,gen]
  | @cons p P ih => simp [cons_pg,ih,gen]

lemma pg_coeff (p : ℝ) (P : Multiset ℝ) (j : ℕ) :
    (pg (p ::ₘ P)).coeff j = (1-p)*(pg P).coeff j + p*(pg P * X).coeff j := by
  rw [cons_pg,add_mul,mul_right_comm (C p),mul_assoc (C p),coeff_add,coeff_C_mul,coeff_C_mul]

lemma pg_nn {P : Multiset ℝ} (h : probs P) (j : ℕ) : 0 ≤ (pg P).coeff j := by
  induction P using Multiset.induction_on generalizing j with
  | empty => simp [pg,coeff_one]; split <;> norm_num
  | @cons p P ih =>
    obtain ⟨hl,hu⟩ := h p (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    rw [pg_coeff]
    refine add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (hi _)) (mul_nonneg hl ?_)
    cases j with
    | zero => simp
    | succ j => rw [coeff_mul_X]; exact hi _

lemma gradient (j : ℕ) (P Q : Multiset ℝ)
    (h : ∀ p R, P+Q = p ::ₘ R →
      p * (pg (p ::ₘ R)).coeff j ≤ p * (pg R).coeff j) :
    P.sum * (pg (P+Q)).coeff j ≤ (derivative (pg P) * pg Q).coeff j := by
  induction P using Multiset.induction_on generalizing Q with
  | empty => simp [pg]
  | @cons p P ih =>
    have e : p ::ₘ P + Q = p ::ₘ (P+Q) := by simp
    have e' : P + (p ::ₘ Q) = p ::ₘ (P+Q) := by simp
    have ha := h p (P+Q) e
    have hb := ih (p ::ₘ Q) (by rw [e',← e]; exact h)
    rw [e'] at hb
    rw [e,Multiset.sum_cons,add_mul,cons_pg p P,derivative_mul]
    simp only [derivative_add,derivative_C,derivative_mul,derivative_X,zero_mul,
      zero_add,mul_one]
    rw [add_mul,mul_assoc,mul_assoc,coeff_add,coeff_C_mul,← pg_add,show (C (1-p)+C p*X)*(derivative (pg P)*pg Q) =
      derivative (pg P)*pg (p ::ₘ Q) by rw [cons_pg]; ring]
    exact add_le_add ha hb

theorem ratio (j : ℕ) {P : Multiset ℝ} (hp : probs P) (hj : (j:ℝ)+1 ≤ P.sum) :
    P.sum * (pg P).coeff j ≤ (pg P).coeff (j+1) * (j+1:ℝ) := by
  induction j generalizing P with
  | _ =>
    rw [← coeff_derivative]
    conv_lhs => rhs; rw [← add_zero P]
    conv_rhs => rw [← mul_one (derivative _),← show pg 0 = 1 by simp [pg]]
    apply gradient
    intro p R he
    rw [add_zero] at he
    subst P
    obtain ⟨hl,hu⟩ := hp p (by simp)
    have hr : probs R := fun q hq => hp q (by simp [hq])
    apply mul_le_mul_of_nonneg_left _ hl
    rw [pg_coeff]
    first
    | rw [coeff_mul_X_zero]; nlinarith [mul_nonneg hl (pg_nn hr 0)]
    | rw [coeff_mul_X]
      rename_i j ih
      rw [Multiset.sum_cons,Nat.cast_succ] at hj
      have hu' : (j:ℝ)+1 ≤ R.sum := by linarith
      have hh : (pg R).coeff j ≤ (pg R).coeff (j+1) := by
        apply le_of_mul_le_mul_right _ (by positivity : 0 < (j:ℝ)+1)
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hu' (pg_nn hr _)).trans (ih hr hu')
      nlinarith

theorem lower_coeff {P : Multiset ℝ} (hp : probs P) (j : ℕ) (hj : (j:ℝ) ≤ P.sum) :
    (pg P).coeff 0 * P.sum^j / j.factorial ≤ (pg P).coeff j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ] at hj
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm ((j:ℝ)+1),← div_div,
      div_le_iff₀ (by positivity),pow_succ,← mul_assoc,mul_div_right_comm]
    apply le_trans _ (ratio j hp hj)
    rw [mul_comm P.sum]
    exact mul_le_mul_of_nonneg_right (ih (by linarith)) (by linarith)

end
end ComplementPairs.Stage.Threshold
