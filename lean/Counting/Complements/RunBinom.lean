import Counting.Complements.RunPoly

namespace ComplementPairs.Stage
open Polynomial

lemma binom_linear {A : Type} [CommRing A] (a b : A) (m k : ℕ) :
    ((C a + C b * X) ^ m).coeff k = (m.choose k : A) * a ^ (m - k) * b ^ k := by
  rw [add_comm (C a), add_pow, finset_sum_coeff]
  have hterm : ∀ i : ℕ,
      ((C b * X) ^ i * (C a) ^ (m - i) * (m.choose i : A[X])).coeff k =
        if i = k then (m.choose i : A) * a ^ (m - i) * b ^ i else 0 := by
    intro i
    have hmul :
        (C b * X) ^ i * (C a) ^ (m - i) * (m.choose i : A[X]) =
          C ((m.choose i : A) * a ^ (m - i) * b ^ i) * X ^ i := by
      rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast]
      simp only [map_mul]
      ring
    rw [hmul, coeff_C_mul_X_pow]
    by_cases h : i = k
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  by_cases hk : k < m + 1
  · simp [Finset.sum_ite_eq', hk]
  · have hlt : m < k := Nat.lt_of_not_ge (by omega)
    simp [Finset.sum_ite_eq', hk, Nat.choose_eq_zero_of_lt hlt]

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.binom_linear
