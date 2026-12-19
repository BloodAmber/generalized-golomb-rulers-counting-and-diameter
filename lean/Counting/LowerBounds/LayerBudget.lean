import Counting.LowerBounds.LayerEnds

noncomputable section
namespace RulerInterval.Layers
open Finset Real Blend
variable {I B : Finset ℕ} {w : ℕ → ℝ} {a i j l b : ℕ}

def singles (I : Finset ℕ) (E : ℕ → ℕ → ℝ) (a : ℕ) :=
  if a ∈ I then ∑ i ∈ I, E a i else 0

def pairs (I : Finset ℕ) (E : ℕ → ℕ → ℝ) (a : ℕ) :=
  ∑ i ∈ I, ∑ j ∈ I, if i+j=a then E i j else 0

lemma single_bound (I : Finset ℕ) (a b : ℕ) :
    singles I (block b) a ≤ (if a ≤ b then (a:ℝ) else 0) := by
  by_cases ha : a ≤ b
  · rw [if_pos ha,singles]
    split
    · unfold block
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      apply Nat.cast_le.mpr
      have hs : I.filter (fun i => a ≤ b ∧ i ≤ b ∧ b < a+i) ⊆ Ioc (b-a) b := by
        intro i hi
        simp only [mem_filter,mem_Ioc] at *
        omega
      exact (card_le_card hs).trans (by rw [Nat.card_Ioc]; omega)
    exact Nat.cast_nonneg _
  simp [singles,block,ha]

lemma pair_bound (I : Finset ℕ) (a b : ℕ) :
    pairs I (block b) a ≤ (if b < a then ((2*b+1-a:ℕ):ℝ) else 0) := by
  have he (i : ℕ) :
      (∑ j ∈ I, if i+j=a then block b i j else 0) =
      if i ≤ a ∧ a-i ∈ I then block b i (a-i) else 0 := by
    by_cases hi : i ≤ a
    · simp only [show ∀ j, i+j=a ↔ j=a-i by intro; omega,sum_ite_eq',hi,true_and]
    simp [hi,show ∀ j, i+j ≠ a by intro; omega]
  unfold pairs
  simp_rw [he]
  rw [← sum_filter]
  unfold block
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  let J := (I.filter (fun i => i ≤ a ∧ a-i ∈ I)).filter
    (fun i => i ≤ b ∧ a-i ≤ b ∧ b < i+(a-i))
  change (J.card:ℝ) ≤ _
  split
  · have hs : J ⊆ Icc (a-b) b := by
      intro i hi
      simp only [J,mem_filter,mem_Icc] at *
      omega
    exact Nat.cast_le.mpr ((card_le_card hs).trans (by rw [Nat.card_Icc]; omega))
  · have he : J = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro i hi
      simp only [J,mem_filter] at hi
      omega
    simp [he]

lemma layer_budget (hI : ∀ i ∈ I, 0 < i) (a b : ℕ) :
    singles I (block b) a + pairs I (block b) a +
      2*(∑ j ∈ I, eligible b a j) ≤ a := by
  apply le_trans (add_le_add_right (add_le_add (single_bound I a b) (pair_bound I a b)) _)
  unfold eligible
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hs : I.filter (fun j => j ≤ b ∧ 2*b+2 ≤ a+j) ⊆ Icc (max 1 (2*b+2-a)) b := by
    intro j hj
    have hp := hI j (mem_filter.mp hj).1
    simp only [mem_filter,mem_Icc] at *
    omega
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card hs)) (by norm_num : (0:ℝ) ≤ 2)) _)
  rw [Nat.card_Icc]
  split_ifs <;> norm_cast <;> omega

end RulerInterval.Layers
#print axioms RulerInterval.Layers.layer_budget
