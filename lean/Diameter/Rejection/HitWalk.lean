import Mathlib.Tactic

namespace Sharpness
noncomputable section

def advance (q : ℝ) (F : ℕ → ℝ) (k : ℕ) := (1-q)*F k + q*F (k+1)

def walk (q : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, F => F
  | n+1, F => advance q (walk q n F)

lemma advance_mono {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {F : ℕ → ℝ}
    (hf : Monotone F) : Monotone (advance q F) := by
  intro i j h
  exact add_le_add (mul_le_mul_of_nonneg_left (hf h) (sub_nonneg.mpr hq'))
    (mul_le_mul_of_nonneg_left (hf (Nat.succ_le_succ h)) hq)

lemma walk_advance (q : ℝ) (n : ℕ) (F : ℕ → ℝ) :
    walk q n (advance q F) = walk q (n+1) F := by
  induction n with
  | zero => simp [walk]
  | succ n ih => rw [walk,ih,← walk]

lemma walk_nn {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {F : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ F k) (n k : ℕ) : 0 ≤ walk q n F k := by
  induction n generalizing k with
  | zero => exact hf k
  | succ n ih =>
    rw [walk,advance]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hq') (ih k)) (mul_nonneg hq (ih _))

lemma walk_term {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {F : ℕ → ℝ}
    (hf : ∀ k, 0 ≤ F k) (n r k : ℕ) :
    (n.choose r:ℝ)*q^r*(1-q)^(n-r)*F (k+r) ≤ walk q n F k := by
  induction n generalizing r k with
  | zero =>
    cases r with
    | zero => simp [walk]
    | succ r => simpa using walk_nn hq hq' hf 0 k
  | succ n ih =>
    rw [walk,advance]
    have h0 := sub_nonneg.mpr hq'
    cases r with
    | zero =>
      have h := mul_le_mul_of_nonneg_left (ih 0 k) h0
      simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Nat.sub_zero,
        add_zero,pow_succ] at h ⊢
      linarith [mul_nonneg hq (walk_nn hq hq' hf n (k+1))]
    | succ r =>
      rw [Nat.choose_succ_succ,Nat.cast_add,pow_succ,Nat.succ_sub_succ]
      have hh := mul_le_mul_of_nonneg_left (ih r (k+1)) hq
      rw [show k+1+r=k+(r+1) by omega] at hh
      by_cases hr : r < n
      · have hl := mul_le_mul_of_nonneg_left (ih (r+1) k) h0
        rw [show n-r=n-(r+1)+1 by omega,pow_succ (1-q)] at hh ⊢
        rw [pow_succ q] at hl
        linarith
      · rw [Nat.choose_eq_zero_of_lt (show n < r+1 by omega),Nat.cast_zero]
        linarith [mul_nonneg h0 (walk_nn hq hq' hf n k)]

end
end Sharpness
#print axioms Sharpness.walk_term
