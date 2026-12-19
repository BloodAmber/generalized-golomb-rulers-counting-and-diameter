import Counting.Complements.PoolGrowth
import Diameter.Rejection.TrialCounts
namespace ComplementPairs
open Adjacency Filter Sharpness Real Finset

theorem band_upper {p c : ℝ} {f : ℕ → ℕ} (hp : 1 < p) (hc : 0 < c)
    (hf : Superlinear.Growth f p c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop,
      (f (K+1):ℝ) ≤ C*(K:ℝ)^p ∧ ∀ i ∈ band K,
      (f i:ℝ) ≤ C*(K:ℝ)^p ∧ (f (K+1-i):ℝ) ≤ C*(K:ℝ)^p ∧
      (population K f i:ℝ) ≤ C*K*(K:ℝ)^p := by
  obtain ⟨A,ha,ht⟩ := trial_counts hp hc hf
  obtain ⟨M,hm⟩ := eventually_atTop.mp ht
  refine ⟨A+1,by positivity,?_⟩
  filter_upwards [ht,eventually_ge_atTop (4*M+600)] with K h hk
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hw := one_le_rpow hk' (by linarith : 0 ≤ p)
  have aux : ∀ j : ℕ, M < j → j ≤ K+1 → (f j:ℝ) ≤ (A+1)*(K:ℝ)^p := by
    rintro (_|j) hj hj'
    · omega
    have hjk : (j:ℝ) ≤ K := by exact_mod_cast (show j ≤ K by omega)
    have he := (hm j (by omega)).2
    push_cast at he
    linarith [mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) hjk
      (by linarith : 0 ≤ p)) ha.le]
  refine ⟨aux _ (by omega) le_rfl,?_⟩
  intro i hi
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  refine ⟨aux _ (by omega) (by omega),aux _ (by omega) (by omega),?_⟩
  have hd : population K f i ≤ 1+(inventoryList f K).length := by
    rw [← population_eq (mem_Icc.mpr (by omega : 1 ≤ i ∧ i ≤ K))]
    exact (Nat.sub_le _ _).trans (Nat.add_le_add_left List.countP_le_length _)
  have he : (population K f i:ℝ) ≤ 1+((inventoryList f K).length:ℝ) := by exact_mod_cast hd
  linarith [h.1,one_le_mul_of_one_le_of_one_le hk' hw]

end ComplementPairs
#print axioms ComplementPairs.band_upper
