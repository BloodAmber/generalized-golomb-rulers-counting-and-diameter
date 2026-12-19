import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RulerInterval
open Finset Real

private lemma beta_mul_exp_le {β : ℝ} (n : ℕ) :
    β * exp (-(β * ((n + 1 : ℕ) : ℝ))) ≤
      exp (-(β * (n : ℝ))) - exp (-(β * ((n + 1 : ℕ) : ℝ))) := by
  have h1 : β ≤ exp β - 1 := by linarith [Real.add_one_le_exp β]
  have h2 : β * exp (-(β * ((n + 1 : ℕ) : ℝ))) ≤
      (exp β - 1) * exp (-(β * ((n + 1 : ℕ) : ℝ))) :=
    mul_le_mul_of_nonneg_right h1 (exp_nonneg _)
  have h3 : (exp β - 1) * exp (-(β * ((n + 1 : ℕ) : ℝ))) =
      exp (-(β * (n : ℝ))) - exp (-(β * ((n + 1 : ℕ) : ℝ))) := by
    rw [sub_mul, one_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
  linarith

private lemma forward_series_aux {β : ℝ} (K n : ℕ) :
    β * (∑ i ∈ Icc (K + 1) n, exp (-(β * (i : ℝ)))) ≤
      exp (-(β * (K : ℝ))) - exp (-(β * ((max K n : ℕ) : ℝ))) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    by_cases h : K ≤ n
    · have hmem : n + 1 ∉ Icc (K + 1) n := by simp
      have hIcc : Icc (K + 1) (n + 1) = insert (n + 1) (Icc (K + 1) n) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      rw [hIcc, sum_insert hmem, mul_add]
      have hmax1 : max K n = n := max_eq_right h
      have hmax2 : max K (n + 1) = n + 1 := max_eq_right (by omega)
      rw [hmax1] at ih
      rw [hmax2]
      linarith [ih, beta_mul_exp_le (β := β) n]
    · have hlt : n + 1 < K + 1 := by omega
      have hIcc : Icc (K + 1) (n + 1) = ∅ := Icc_eq_empty_of_lt hlt
      have hmax : max K (n + 1) = K := max_eq_left (by omega)
      simp [hIcc, hmax]

theorem forward_series {β : ℝ} (hb : 0 < β) (K n : ℕ) :
    (∑ i ∈ Icc (K + 1) n, exp (-(β * (i : ℝ)))) ≤ exp (-(β * K)) / β := by
  rw [le_div_iff₀ hb, mul_comm]
  have h1 := forward_series_aux (β := β) K n
  have h2 : 0 ≤ exp (-(β * ((max K n : ℕ) : ℝ))) := exp_nonneg _
  linarith

theorem backward_series {β : ℝ} (hb : 0 < β) (hs : β ≤ 1) (m : ℕ) :
    (∑ i ∈ Icc 1 m, exp (-(β * ((m : ℝ) - i)))) ≤ 2 / β := by
  cases m with
  | zero =>
    simp only [Icc_eq_empty_of_lt (by omega : 0 < 1), sum_empty]
    positivity
  | succ k =>
    have hmem : k + 1 ∉ Icc 1 k := by simp
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    rw [hIcc, sum_insert hmem]
    have htop : exp (-(β * (((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)))) = 1 := by simp
    rw [htop]
    have hsum :
        (∑ i ∈ Icc 1 k, exp (-(β * (((k + 1 : ℕ) : ℝ) - (i : ℝ))))) =
          ∑ j ∈ Icc (0 + 1) k, exp (-(β * (j : ℝ))) := by
      refine Finset.sum_bij (fun i _ => k + 1 - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [mem_Icc] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ h
        dsimp only at h
        simp only [mem_Icc] at hi₁ hi₂
        omega
      · intro j hj
        refine ⟨k + 1 - j, ?_, ?_⟩
        · simp only [mem_Icc] at hj ⊢
          omega
        · dsimp only
          simp only [mem_Icc] at hj
          omega
      · intro i hi
        simp only [mem_Icc] at hi
        congr 2
        rw [Nat.cast_sub (by omega : i ≤ k + 1)]
    rw [hsum]
    have hf := forward_series hb 0 k
    simp only [Nat.cast_zero, mul_zero, neg_zero, exp_zero] at hf
    have h1 : (1 : ℝ) ≤ 1 / β := by
      rw [le_div_iff₀ hb]
      linarith
    have h2 : (1 : ℝ) / β + 1 / β = 2 / β := by ring
    linarith

#print axioms forward_series
#print axioms backward_series

end RulerInterval
