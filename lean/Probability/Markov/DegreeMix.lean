import Probability.Markov.TruncatedKernel

namespace RulerInterval
open RulerScaling Finset
noncomputable section

variable {K L : ℕ}
local notation "D" => Icc L K
local notation "P" => transitionKernel (K+1) (stockR K L)
local notation "d" => degree K L

lemma alphabet (hl : 1 ≤ L) {i : ℕ} (hi : i ∈ D) : i ∈ Icc 1 K :=
  mem_Icc.mpr ⟨hl.trans (mem_Icc.mp hi).1,(mem_Icc.mp hi).2⟩

lemma positive_degree (hl : 1 ≤ L) (hu : L ≤ K) {i : ℕ} (hi : i ∈ D) :
    0 < (d i:ℝ) := Nat.cast_pos.mpr (degree_pos hu (mem_Icc.mp (alphabet hl hi)).1)

lemma stochastic (hl : 1 ≤ L) (hu : L ≤ K) {i : ℕ} (hi : i ∈ D) :
    ∑ j ∈ D, P i j = 1 := by
  have r := regular hl hu
  have hi' := mem_Icc.mp (alphabet hl hi)
  rw [← transitionKernel_row_sum r.size r.pos r.strict hi'.1 hi'.2]
  refine sum_subset (fun j hj => alphabet hl hj) ?_
  intro j hj hj'
  simp [kernel_eq hl hu (alphabet hl hi) hj,hj']

lemma kernel_active (hl : 1 ≤ L) (hu : L ≤ K) {i j : ℕ} (hi : i ∈ D) (hj : j ∈ D)
    (h : K+1 ≤ i+j) : P i j = 1/(d i:ℝ) := by
  rw [kernel_eq hl hu (alphabet hl hi) (alphabet hl hj),if_pos ⟨hj,h⟩]

lemma two_step (hl : 1 ≤ L) (hu : L ≤ K) {i j : ℕ} (hi : i ∈ D) (hj : j ∈ D) :
    (d j:ℝ)/(K:ℝ)^2 ≤ ∑ y ∈ D, P i y * P y j := by
  let S := Icc (max L (max (K+1-i) (K+1-j))) K
  have hs : S ⊆ D := by
    intro y hy
    simp only [S,mem_Icc] at hy ⊢
    omega
  have hcard : S.card = min (d i) (d j) := by
    unfold S
    rw [Nat.card_Icc]
    unfold degree
    simp only [mem_Icc] at hi hj
    omega
  have hk : 0 < (K:ℝ) := by exact_mod_cast hl.trans hu
  have hd := positive_degree hl hu hi
  have hm : (d i:ℝ)*(d j:ℝ) ≤ S.card*(K:ℝ) := by
    rw [hcard]
    have h1 : d i ≤ K := (min_le_left _ _).trans (mem_Icc.mp hi).2
    have h2 : d j ≤ K := (min_le_left _ _).trans (mem_Icc.mp hj).2
    rcases le_total (d i) (d j) with he|he
    · rw [min_eq_left he]
      exact_mod_cast Nat.mul_le_mul_left _ h2
    · rw [min_eq_right he,mul_comm (d i:ℝ)]
      exact_mod_cast Nat.mul_le_mul_left _ h1
  calc
    _ ≤ ∑ _y ∈ S, (1/(d i:ℝ))*(1/(K:ℝ)) := by
      rw [sum_const,nsmul_eq_mul]
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hm hk.le]
    _ ≤ ∑ y ∈ S, P i y * P y j := by
      refine sum_le_sum fun y hy => ?_
      have hym := hs hy
      simp only [S,mem_Icc] at hy
      rw [kernel_active hl hu hi hym (by omega),kernel_active hl hu hym hj (by omega)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact one_div_le_one_div_of_le (positive_degree hl hu hym)
        (Nat.cast_le.mpr ((min_le_left _ _).trans hy.2))
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro y hy _
      have r := regular hl hu
      have hn {x : ℕ} (hx : x ∈ D) (z : ℕ) := transitionKernel_nonneg r.size r.nn r.pos r.strict
        (mem_Icc.mp (alphabet hl hx)).1 (mem_Icc.mp (alphabet hl hx)).2 z
      exact mul_nonneg (hn hi _) (hn hy _)
end
end RulerInterval
#print axioms RulerInterval.two_step
