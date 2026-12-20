import Counting.Relative.FineKernel

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S R : ℕ} {c : ℝ}

structure TiltRange (K R : ℕ) (c : ℝ) : Prop where
  hk : 30 ≤ K
  hl : 12000000 ≤ log K
  hr : 1 ≤ R
  upper : (R:ℝ) ≤ base K
  pos : 0 < c
  cap : c ≤ base K
  far : c+6 ≤ c*R

theorem wide_targets {g : List ℕ} {K : ℕ} (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hR : (R:ℝ) ≤ base K) (hp : ∀ y ∈ g, 0 < y) (hv : legalTo K g) (d : ℕ) :
    ((targets (R*K) d g).card:ℝ) ≤ 11*base K^81 := by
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
  have h7 : ((min d (R*K):ℕ):ℝ) ≤ base K*K := by
    apply (Nat.cast_le.mpr (min_le_right _ _)).trans
    push_cast
    exact mul_le_mul_of_nonneg_right hR (by positivity)
  have he : base K*K = base K^121 := by rw [pow_succ,base_pow K (by omega),mul_comm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < base K^40)
  linarith [targets_cost hp b (R*K) d,deficit_cost h5 hv,
    mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α:=ℝ) (targets (R*K) d g).card),
    (Nat.cast_le.mpr h5 : (b:ℝ) ≤ K),base_pow K (by omega),
    pow_le_pow_right₀ h1 (by decide : 120 ≤ 121)]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.wide_targets
