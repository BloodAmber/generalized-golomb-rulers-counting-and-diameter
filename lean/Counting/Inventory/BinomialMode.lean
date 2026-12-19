import Mathlib.Tactic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial Mode Lower Bound

When the mean of a binomial distribution is an integer `k ≤ n`, the term at `k`
is maximal among all `n + 1` terms in the binomial expansion of `(k + (n - k)) ^ n`,
yielding the lower bound `n ^ n ≤ (n + 1) * n.choose k * k ^ k * (n - k) ^ (n - k)`.
-/

namespace Inventory

private lemma binomial_term_step_le (n k j : ℕ) (hjk : j < k) (hk : k ≤ n) :
    n.choose j * k ^ j * (n - k) ^ (n - j) ≤
      n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) := by
  have hjn : j + 1 ≤ n := by omega
  have hsub : n - j = n - (j + 1) + 1 := by omega
  have hchoose : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) :=
    Nat.choose_succ_right_eq n j
  have hmul : (j + 1) * (n - k) ≤ k * (n - j) :=
    Nat.mul_le_mul (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
  calc
    (j + 1) * (n.choose j * k ^ j * (n - k) ^ (n - j))
        = (j + 1) * (n.choose j * k ^ j * ((n - k) ^ (n - (j + 1)) * (n - k))) := by
            rw [hsub, pow_succ]
    _ = ((j + 1) * (n - k)) * (n.choose j * k ^ j * (n - k) ^ (n - (j + 1))) := by ring
    _ ≤ (k * (n - j)) * (n.choose j * k ^ j * (n - k) ^ (n - (j + 1))) :=
            Nat.mul_le_mul_right _ hmul
    _ = (n.choose j * (n - j)) * (k ^ j * k) * (n - k) ^ (n - (j + 1)) := by ring
    _ = (n.choose (j + 1) * (j + 1)) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) := by
            rw [← hchoose, ← pow_succ]
    _ = (j + 1) * (n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1))) := by ring

private lemma binomial_term_step_ge (n k j : ℕ) (hkj : k ≤ j) (hjn : j + 1 ≤ n) :
    n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) ≤
      n.choose j * k ^ j * (n - k) ^ (n - j) := by
  have hsub : n - j = n - (j + 1) + 1 := by omega
  have hchoose : n.choose (j + 1) * (j + 1) = n.choose j * (n - j) :=
    Nat.choose_succ_right_eq n j
  have hmul : k * (n - j) ≤ (j + 1) * (n - k) :=
    Nat.mul_le_mul (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos j)
  calc
    (j + 1) * (n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)))
        = (n.choose (j + 1) * (j + 1)) * (k ^ j * k) * (n - k) ^ (n - (j + 1)) := by
            rw [pow_succ]; ring
    _ = (n.choose j * (n - j)) * (k ^ j * k) * (n - k) ^ (n - (j + 1)) := by
            rw [hchoose]
    _ = (k * (n - j)) * (n.choose j * k ^ j * (n - k) ^ (n - (j + 1))) := by ring
    _ ≤ ((j + 1) * (n - k)) * (n.choose j * k ^ j * (n - k) ^ (n - (j + 1))) :=
            Nat.mul_le_mul_right _ hmul
    _ = (j + 1) * (n.choose j * k ^ j * ((n - k) ^ (n - (j + 1)) * (n - k))) := by ring
    _ = (j + 1) * (n.choose j * k ^ j * (n - k) ^ (n - j)) := by
            rw [hsub, pow_succ]

private lemma binomial_term_le_mode (n k j : ℕ) (hk : k ≤ n) (hj : j ≤ n) :
    n.choose j * k ^ j * (n - k) ^ (n - j) ≤
      n.choose k * k ^ k * (n - k) ^ (n - k) := by
  by_cases hjk : j ≤ k
  · have hleft : ∀ d j, j + d = k →
        n.choose j * k ^ j * (n - k) ^ (n - j) ≤
          n.choose k * k ^ k * (n - k) ^ (n - k) := by
      intro d
      induction d with
      | zero =>
        intro j h
        have : j = k := by omega
        subst this
        exact le_rfl
      | succ d ih =>
        intro j h
        calc
          n.choose j * k ^ j * (n - k) ^ (n - j)
              ≤ n.choose (j + 1) * k ^ (j + 1) * (n - k) ^ (n - (j + 1)) :=
                binomial_term_step_le n k j (by omega) hk
          _ ≤ n.choose k * k ^ k * (n - k) ^ (n - k) :=
                ih (j + 1) (by omega)
    exact hleft (k - j) j (by omega)
  · have hright : ∀ d, k + d ≤ n →
        n.choose (k + d) * k ^ (k + d) * (n - k) ^ (n - (k + d)) ≤
          n.choose k * k ^ k * (n - k) ^ (n - k) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp
      | succ d ih =>
        intro hd
        calc
          n.choose (k + (d + 1)) * k ^ (k + (d + 1)) * (n - k) ^ (n - (k + (d + 1)))
              = n.choose (k + d + 1) * k ^ (k + d + 1) * (n - k) ^ (n - (k + d + 1)) := by
                  simp only [Nat.add_assoc]
          _ ≤ n.choose (k + d) * k ^ (k + d) * (n - k) ^ (n - (k + d)) :=
                  binomial_term_step_ge n k (k + d) (by omega) (by omega)
          _ ≤ n.choose k * k ^ k * (n - k) ^ (n - k) :=
                  ih (by omega)
    have hkj : k + (j - k) = j := by omega
    have := hright (j - k) (by omega)
    rwa [hkj] at this

private lemma binomial_mode_nat (n k : ℕ) (hk : k ≤ n) :
    n ^ n ≤ (n + 1) * n.choose k * k ^ k * (n - k) ^ (n - k) := by
  have hpow : n ^ n = ∑ j ∈ Finset.range (n + 1), n.choose j * k ^ j * (n - k) ^ (n - j) := by
    calc
      n ^ n = (k + (n - k)) ^ n := by rw [Nat.add_sub_of_le hk]
      _ = ∑ j ∈ Finset.range (n + 1), k ^ j * (n - k) ^ (n - j) * n.choose j :=
            add_pow k (n - k) n
      _ = ∑ j ∈ Finset.range (n + 1), n.choose j * k ^ j * (n - k) ^ (n - j) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            ring
  rw [hpow]
  calc
    ∑ j ∈ Finset.range (n + 1), n.choose j * k ^ j * (n - k) ^ (n - j)
        ≤ ∑ _j ∈ Finset.range (n + 1), n.choose k * k ^ k * (n - k) ^ (n - k) := by
          refine Finset.sum_le_sum ?_
          intro j hj
          exact binomial_term_le_mode n k j hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (n + 1) * (n.choose k * k ^ k * (n - k) ^ (n - k)) := by
          simp
    _ = (n + 1) * n.choose k * k ^ k * (n - k) ^ (n - k) := by ring

theorem binomial_mode (n k : ℕ) (hk : k ≤ n) :
    (n : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose k : ℝ) * (k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) := by
  have h : ((n ^ n : ℕ) : ℝ) ≤
      (((n + 1) * n.choose k * k ^ k * (n - k) ^ (n - k) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (binomial_mode_nat n k hk)
  simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using h

#print axioms Inventory.binomial_mode

end Inventory
