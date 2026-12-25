import Counting.Relative.SparseBridge

namespace RulerInterval.Relative.Fine
open Finset Real

private lemma sum_powerset_pow_card (E : Finset ℕ) (x : ℝ) :
    ∑ A ∈ E.powerset, x ^ A.card = (1 + x) ^ E.card := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hA hA'
      rcases Finset.mem_image.mp hA' with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hA (Finset.mem_insert_self a B))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
      intro A hA B hB hab
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
      simpa [Finset.erase_insert haA, Finset.erase_insert haB] using
        congrArg (fun t => t.erase a) hab
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hsum : ∑ A ∈ s.powerset, x ^ (insert a A).card =
        x * ∑ A ∈ s.powerset, x ^ A.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
      rw [Finset.card_insert_of_not_mem haA, pow_succ']
    rw [hsum, ih, Finset.card_insert_of_not_mem ha, pow_succ']
    ring

theorem block_entropy (E : Finset ℕ) (m : ℕ) {K : ℕ} (hk : 1 ≤ K) :
    (((E.powerset.filter fun A => A.card ≤ m).card):ℝ) ≤
      exp ((m:ℝ)*log K + E.card / (K:ℝ)) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hinv_nonneg : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
  have hinv_le : (1 : ℝ) / (K : ℝ) ≤ 1 := by
    rw [div_le_one hKpos]
    exact hK1
  let S := E.powerset.filter fun A => A.card ≤ m
  have h1 : (S.card : ℝ) * (1 / (K : ℝ)) ^ m ≤ ∑ A ∈ S, (1 / (K : ℝ)) ^ A.card := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun A hA => ?_
    exact pow_le_pow_of_le_one hinv_nonneg hinv_le (Finset.mem_filter.mp hA).2
  have h2 : ∑ A ∈ S, (1 / (K : ℝ)) ^ A.card ≤ ∑ A ∈ E.powerset, (1 / (K : ℝ)) ^ A.card := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
    intro A _ _
    positivity
  have h3 : ∑ A ∈ E.powerset, (1 / (K : ℝ)) ^ A.card ≤ exp ((E.card : ℝ) / (K : ℝ)) := by
    rw [sum_powerset_pow_card]
    have hle : (1 : ℝ) + 1 / (K : ℝ) ≤ exp (1 / (K : ℝ)) := by
      simpa [add_comm] using Real.add_one_le_exp (1 / (K : ℝ))
    calc
      (1 + 1 / (K : ℝ)) ^ E.card ≤ (exp (1 / (K : ℝ))) ^ E.card :=
        pow_le_pow_left₀ (by positivity) hle _
      _ = exp ((E.card : ℝ) * (1 / (K : ℝ))) := by rw [← Real.exp_nat_mul]
      _ = exp ((E.card : ℝ) / (K : ℝ)) := by rw [mul_one_div]
  have hprod : (S.card : ℝ) * (1 / (K : ℝ)) ^ m ≤ exp ((E.card : ℝ) / (K : ℝ)) :=
    (h1.trans h2).trans h3
  have hmul : (S.card : ℝ) ≤ exp ((E.card : ℝ) / (K : ℝ)) * (K : ℝ) ^ m := by
    have hcancel : (S.card : ℝ) = ((S.card : ℝ) * (1 / (K : ℝ)) ^ m) * (K : ℝ) ^ m := by
      rw [mul_assoc, ← mul_pow, one_div_mul_cancel hKpos.ne', one_pow, mul_one]
    rw [hcancel]
    exact mul_le_mul_of_nonneg_right hprod (by positivity)
  have hKm : (K : ℝ) ^ m = exp ((m : ℝ) * log (K : ℝ)) := by
    rw [← Real.exp_log hKpos, ← Real.exp_nat_mul, Real.exp_log hKpos]
  calc
    (S.card : ℝ) ≤ exp ((E.card : ℝ) / (K : ℝ)) * (K : ℝ) ^ m := hmul
    _ = exp ((m : ℝ) * log (K : ℝ)) * exp ((E.card : ℝ) / (K : ℝ)) := by
      rw [hKm, mul_comm]
    _ = exp ((m : ℝ) * log (K : ℝ) + (E.card : ℝ) / (K : ℝ)) := by
      rw [← Real.exp_add]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.block_entropy
