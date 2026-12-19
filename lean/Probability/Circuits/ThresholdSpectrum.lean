import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

noncomputable section
open Classical Matrix Finset

namespace ThresholdSpectrum

def P (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => if K ≤ i.val + j.val + 1 then 1 / ((i.val : ℝ) + 1) else 0

private def B (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => (Nat.choose i.val j.val : ℝ)

private def RB (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j => (Nat.choose (K - 1 - i.val) j.val : ℝ)

private def T (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k j =>
    if k ≤ j then (-1 : ℝ) ^ k.val * (Nat.choose (K - 1 - k.val) (j.val - k.val) : ℝ) else 0

private def D (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal fun j : Fin K => 1 / ((j.val : ℝ) + 1)

private lemma hockey_stick (n j : ℕ) :
    ∑ m ∈ Finset.range (n + 1), Nat.choose m j = Nat.choose (n + 1) (j + 1) := by
  induction n with
  | zero =>
    cases j with
    | zero => simp
    | succ j' =>
      simp [Nat.choose_eq_zero_of_lt (by omega : 1 < j' + 1 + 1)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_comm, ← Nat.choose_succ_succ]

private lemma rev_choose_sum (i : ℕ) :
    ∀ n j : ℕ, i ≤ n →
      ∑ k ∈ Finset.range (j + 1),
        (Nat.choose i k : ℝ) * ((-1 : ℝ) ^ k * (Nat.choose (n - k) (j - k) : ℝ)) =
      (Nat.choose (n - i) j : ℝ) := by
  induction i with
  | zero =>
    intro n j _
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp
    · simp
  | succ i ih =>
    intro n j hin
    cases j with
    | zero =>
      simp
    | succ j' =>
      rw [Finset.sum_range_succ']
      have hsplit :
          ∑ k ∈ Finset.range (j' + 1),
            (Nat.choose (i + 1) (k + 1) : ℝ) *
              ((-1 : ℝ) ^ (k + 1) * (Nat.choose (n - (k + 1)) (j' + 1 - (k + 1)) : ℝ)) =
          (∑ k ∈ Finset.range (j' + 1),
            (Nat.choose i (k + 1) : ℝ) *
              ((-1 : ℝ) ^ (k + 1) * (Nat.choose (n - (k + 1)) (j' + 1 - (k + 1)) : ℝ))) -
          (∑ k ∈ Finset.range (j' + 1),
            (Nat.choose i k : ℝ) *
              ((-1 : ℝ) ^ k * (Nat.choose ((n - 1) - k) (j' - k) : ℝ))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsub1 : n - (k + 1) = (n - 1) - k := by omega
        have hsub2 : j' + 1 - (k + 1) = j' - k := by omega
        rw [Nat.choose_succ_succ, hsub1, hsub2]
        push_cast
        ring
      rw [hsplit]
      have hterm0 :
          (Nat.choose (i + 1) 0 : ℝ) * ((-1 : ℝ) ^ 0 * (Nat.choose (n - 0) (j' + 1 - 0) : ℝ)) =
          (Nat.choose i 0 : ℝ) * ((-1 : ℝ) ^ 0 * (Nat.choose (n - 0) (j' + 1 - 0) : ℝ)) := by
        simp
      rw [hterm0]
      have hfirst :
          (∑ k ∈ Finset.range (j' + 1),
            (Nat.choose i (k + 1) : ℝ) *
              ((-1 : ℝ) ^ (k + 1) * (Nat.choose (n - (k + 1)) (j' + 1 - (k + 1)) : ℝ))) +
          (Nat.choose i 0 : ℝ) * ((-1 : ℝ) ^ 0 * (Nat.choose (n - 0) (j' + 1 - 0) : ℝ)) =
          (Nat.choose (n - i) (j' + 1) : ℝ) := by
        have h := ih n (j' + 1) (by omega)
        rwa [Finset.sum_range_succ'] at h
      have hsecond :
          ∑ k ∈ Finset.range (j' + 1),
            (Nat.choose i k : ℝ) *
              ((-1 : ℝ) ^ k * (Nat.choose ((n - 1) - k) (j' - k) : ℝ)) =
          (Nat.choose ((n - 1) - i) j' : ℝ) :=
        ih (n - 1) j' (by omega)
      have hcombine :
          (∑ k ∈ Finset.range (j' + 1),
            (Nat.choose i (k + 1) : ℝ) *
              ((-1 : ℝ) ^ (k + 1) * (Nat.choose (n - (k + 1)) (j' + 1 - (k + 1)) : ℝ))) -
          (∑ k ∈ Finset.range (j' + 1),
            (Nat.choose i k : ℝ) *
              ((-1 : ℝ) ^ k * (Nat.choose ((n - 1) - k) (j' - k) : ℝ))) +
          (Nat.choose i 0 : ℝ) * ((-1 : ℝ) ^ 0 * (Nat.choose (n - 0) (j' + 1 - 0) : ℝ)) =
          (Nat.choose (n - i) (j' + 1) : ℝ) - (Nat.choose ((n - 1) - i) j' : ℝ) := by
        linarith
      rw [hcombine]
      have hni : n - i = (n - (i + 1)) + 1 := by omega
      have hn1i : (n - 1) - i = n - (i + 1) := by omega
      rw [hni, hn1i, Nat.choose_succ_succ]
      push_cast
      ring

private lemma P_mul_RB (K : ℕ) : P K * RB K = B K * D K := by
  ext i j
  simp only [D]
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [P, RB, B, Matrix.of_apply]
  have hrev :
      ∑ k : Fin K,
        (if K ≤ i.val + k.val + 1 then 1 / ((i.val : ℝ) + 1) else 0) *
          (Nat.choose (K - 1 - k.val) j.val : ℝ) =
      ∑ k : Fin K,
        (if k.val ≤ i.val then 1 / ((i.val : ℝ) + 1) else 0) *
          (Nat.choose k.val j.val : ℝ) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    have hk : (Fin.revPerm k).val = K - 1 - k.val := by
      change k.rev.val = K - 1 - k.val
      rw [Fin.val_rev]
      omega
    have hcond : K ≤ i.val + k.val + 1 ↔ (Fin.revPerm k).val ≤ i.val := by
      rw [hk]; omega
    rw [← hk]
    by_cases h : (Fin.revPerm k).val ≤ i.val
    · rw [if_pos (hcond.mpr h), if_pos h]
    · rw [if_neg (mt hcond.mp h), if_neg h]
  rw [hrev]
  have hpull :
      ∑ k : Fin K,
        (if k.val ≤ i.val then 1 / ((i.val : ℝ) + 1) else 0) * (Nat.choose k.val j.val : ℝ) =
      (1 / ((i.val : ℝ) + 1)) *
        ∑ k : Fin K, if k.val ≤ i.val then (Nat.choose k.val j.val : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [hpull]
  have hsum_eq :
      (∑ k : Fin K, if k.val ≤ i.val then (Nat.choose k.val j.val : ℝ) else 0) =
      ∑ m ∈ Finset.range (i.val + 1), (Nat.choose m j.val : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun m => if m ≤ i.val then (Nat.choose m j.val : ℝ) else 0) K]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hsum_eq]
  have hhs : (∑ m ∈ Finset.range (i.val + 1), (Nat.choose m j.val : ℝ)) =
      (Nat.choose (i.val + 1) (j.val + 1) : ℝ) := by
    exact_mod_cast hockey_stick i.val j.val
  rw [hhs]
  have habs : ((i.val + 1 : ℕ) : ℝ) * (Nat.choose i.val j.val : ℝ) =
      (Nat.choose (i.val + 1) (j.val + 1) : ℝ) * ((j.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_mul_choose_eq i.val j.val
  push_cast at habs
  have hi0 : (i.val : ℝ) + 1 ≠ 0 := by positivity
  have hj0 : (j.val : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hi0, hj0]
  linarith

private lemma RB_eq_B_mul_T (K : ℕ) : RB K = B K * T K := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [RB, B, T, Matrix.of_apply]
  have hsum :
      ∑ k : Fin K,
        (Nat.choose i.val k.val : ℝ) *
          (if k ≤ j then (-1 : ℝ) ^ k.val * (Nat.choose (K - 1 - k.val) (j.val - k.val) : ℝ)
            else 0) =
      ∑ k ∈ Finset.range (j.val + 1),
        (Nat.choose i.val k : ℝ) *
          ((-1 : ℝ) ^ k * (Nat.choose (K - 1 - k) (j.val - k) : ℝ)) := by
    have h1 :
        ∑ k : Fin K,
          (Nat.choose i.val k.val : ℝ) *
            (if k ≤ j then (-1 : ℝ) ^ k.val * (Nat.choose (K - 1 - k.val) (j.val - k.val) : ℝ)
              else 0) =
        ∑ k : Fin K,
          if k.val ≤ j.val then
            (Nat.choose i.val k.val : ℝ) *
              ((-1 : ℝ) ^ k.val * (Nat.choose (K - 1 - k.val) (j.val - k.val) : ℝ))
          else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hle : k ≤ j ↔ k.val ≤ j.val := Iff.rfl
      by_cases h : k.val ≤ j.val
      · rw [if_pos (hle.mpr h), if_pos h]
      · rw [if_neg (mt hle.mp h), if_neg h, mul_zero]
    rw [h1, Fin.sum_univ_eq_sum_range (fun k =>
      if k ≤ j.val then
        (Nat.choose i.val k : ℝ) *
          ((-1 : ℝ) ^ k * (Nat.choose (K - 1 - k) (j.val - k) : ℝ))
      else 0) K]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hsum]
  exact (rev_choose_sum i.val (K - 1) j.val (by omega)).symm

private lemma det_B (K : ℕ) : (B K).det = 1 := by
  have htri : (B K).BlockTriangular OrderDual.toDual := by
    intro i j hij
    simp only [B, Matrix.of_apply]
    have hlt : i.val < j.val := hij
    simp [Nat.choose_eq_zero_of_lt hlt]
  rw [Matrix.det_of_lowerTriangular (B K) htri]
  simp [B]

private lemma det_T (K : ℕ) : (T K).det = ∏ j : Fin K, (-1 : ℝ) ^ j.val := by
  have htri : (T K).BlockTriangular id := by
    intro i j hij
    simp only [T, Matrix.of_apply]
    have hnot : ¬ (i ≤ j) := not_le_of_gt hij
    rw [if_neg hnot]
  rw [Matrix.det_of_upperTriangular htri]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [T]

private lemma det_zT_sub_D (K : ℕ) (z : ℝ) :
    (z • T K - D K).det =
      ∏ j : Fin K, (z * (-1 : ℝ) ^ j.val - 1 / ((j.val : ℝ) + 1)) := by
  have htri : (z • T K - D K).BlockTriangular id := by
    intro i j hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, T, D, Matrix.of_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    have hnot : ¬ (i ≤ j) := not_le_of_gt hij
    have hne : i ≠ j := ne_of_gt hij
    rw [if_neg hnot, if_neg hne]
    ring
  rw [Matrix.det_of_upperTriangular htri]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [T, D]

theorem spectrum (K : ℕ) (z : ℝ) :
    (z • (1 : Matrix (Fin K) (Fin K) ℝ) - P K).det =
      ∏ j : Fin K, (z - (-1 : ℝ) ^ j.val / ((j.val : ℝ) + 1)) := by
  have hmul :
      (z • (1 : Matrix (Fin K) (Fin K) ℝ) - P K) * (B K * T K) =
      B K * (z • T K - D K) := by
    have hP : P K * (B K * T K) = B K * D K := by
      rw [← RB_eq_B_mul_T, P_mul_RB]
    rw [sub_mul, smul_mul, one_mul, hP, mul_sub, mul_smul_comm]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, det_B, det_T, det_zT_sub_D] at hdet
  simp only [one_mul, mul_one] at hdet
  have hprod :
      (∏ j : Fin K, (z * (-1 : ℝ) ^ j.val - 1 / ((j.val : ℝ) + 1))) =
      (∏ j : Fin K, (-1 : ℝ) ^ j.val) *
        (∏ j : Fin K, (z - (-1 : ℝ) ^ j.val / ((j.val : ℝ) + 1))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hsq : (-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      z * (-1 : ℝ) ^ j.val - 1 / ((j.val : ℝ) + 1)
          = z * (-1 : ℝ) ^ j.val - ((-1 : ℝ) ^ j.val * (-1 : ℝ) ^ j.val) / ((j.val : ℝ) + 1) := by
            rw [hsq]
      _ = (-1 : ℝ) ^ j.val * (z - (-1 : ℝ) ^ j.val / ((j.val : ℝ) + 1)) := by
            ring
  rw [hprod, mul_comm (∏ j : Fin K, (-1 : ℝ) ^ j.val)] at hdet
  have hne : (∏ j : Fin K, (-1 : ℝ) ^ j.val) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    exact pow_ne_zero j.val (by norm_num)
  exact mul_right_cancel₀ hne hdet

#print axioms spectrum

end ThresholdSpectrum
