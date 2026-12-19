import Counting.Relative.LocalChoices

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset LMTransfer Real
open LMScale (base base_large base_pow)

lemma deficit_cost {g : List ℕ} {K b : ℕ} (hb : b ≤ K) (hv : legalTo K g) :
    (g.map (deficit b)).sum ≤ (b:ℝ)^3 := by
  rw [sum_prices (K:=b) (w:=deficit b) (fun i hi => if_neg hi)]
  apply le_trans (b:=∑ _i ∈ Icc 1 b, (b:ℝ)*b)
  · apply sum_le_sum
    intro i hi
    have h := (mem_Icc.mp hi).2
    have hh : g.count i ≤ b := (count_le_count_segSums g i).trans
      ((hv i (h.trans hb)).trans ((Nat.sub_le _ _).trans h))
    exact mul_le_mul (Nat.cast_le.mpr hh)
      (by rw [deficit,if_pos hi]; simp) (deficit_nn _ _) (by positivity)
  simp [Nat.card_Icc]; ring_nf; exact le_rfl

theorem target_bound {g : List ℕ} {K : ℕ} (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hp : ∀ y ∈ g, 0 < y) (hv : legalTo K g) (d : ℕ) :
    ((targets (6*K) d g).card:ℝ) ≤ 16*base K^80 := by
  let b := ⌈base K^40⌉₊
  have hx : 2 ≤ base K := by nlinarith [base_large K hl]
  have h1 : 1 ≤ base K := by linarith
  have h2 : 1 ≤ base K^40 := one_le_pow₀ h1
  have h3 : base K^40 ≤ (b:ℝ) := Nat.le_ceil _
  have h4 : (b:ℝ) ≤ 2*base K^40 := by
    have : (b:ℝ) < base K^40+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have h5 : b ≤ K := by
    have he : (b:ℝ) ≤ (K:ℝ) := by
      rw [← base_pow K (by omega)]
      have := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ base K^40)
      linarith [pow_le_pow_right₀ h1 (by decide : 41 ≤ 120)]
    exact_mod_cast he
  have h6 := pow_le_pow_left₀ (by positivity) h4 3
  have h7 : ((min d (6*K):ℕ):ℝ) ≤ 6*(K:ℝ) := by exact_mod_cast min_le_right _ _
  apply le_of_mul_le_mul_left _ (by positivity : 0 < base K^40)
  linarith [targets_cost hp b (6*K) d,deficit_cost h5 hv,
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) (targets (6*K) d g).card),
    (Nat.cast_le.mpr h5 : (b:ℝ) ≤ K),base_pow K (by omega),Nat.cast_nonneg (α:=ℝ) K]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.target_bound
