import Counting.Relative.SparseCount
import Counting.Relative.FineOrbits

namespace RulerInterval.Relative.Fine
open Greedy Finset Marks Layers Deletion Real Filter Layers.Scale

lemma block_cost {K n a : ℕ} (hn : K^3 ≤ 3*n)
    (ha : 0 < a) (hb : 2*a ≤ n) :
    K^2 / (n/(2*a)) * K ≤ 12*a := by
  let q := n/(2*a)
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < 2*a)).mpr (by simpa)
  have ht : n ≤ 4*a*q := by
    have h1 : n < (q+1)*(2*a) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*a)).mp
      (Nat.lt_succ_self q)
    nlinarith [Nat.mul_le_mul_left a hq]
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    _ = K^2 / q * q * K := by ring
    _ ≤ K^2 * K := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ _ := by nlinarith

lemma sparse_parameters {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ a : ℕ, 0 < a → (a:ℝ) ≤ δ * scale (layer 1 n) →
      2*a ≤ n ∧ ∃ m : ℕ, (m:ℝ) ≤ 12*δ*unit 2 (layer 1 n) ∧
      ∀ A ∈ sets n lmCap, A.card < n/(2*a)*(m+1) := by
  have h := layer_limit one_pos
  filter_upwards [h.eventually (eventually_ge_atTop 8),
    (log_limit.comp h).eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop.comp h).eventually (eventually_ge_atTop (6*δ))]
    with n hk hl hdK
  let K := layer 1 n
  change 8 ≤ K at hk
  change 1 ≤ log K at hl
  change 6*δ ≤ (K:ℝ) at hdK
  have hk' : (8:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have hn : (K:ℝ)^3 ≤ 3*n := by
    have hb : 1*(K:ℝ)^3/3 ≤ n := (layer_bracket one_pos n).1
    linarith
  intro a ha hu
  have hs : scale K ≤ (K:ℝ)^2 := by
    unfold scale loss
    exact (div_le_self (div_nonneg (sq_nonneg _) (by linarith)) hl).trans (div_le_self (by positivity) hl)
  have hb : 2*a ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    nlinarith [hu.trans (mul_le_mul_of_nonneg_left hs hd.le),
      mul_le_mul_of_nonneg_right hdK (sq_nonneg (K:ℝ))]
  let q := n/(2*a)
  let m := K^2/q
  refine ⟨hb,m,?_,?_⟩
  · have hc : (m:ℝ)*K ≤ 12*a := by
      exact_mod_cast block_cost (K:=K)
        (show K^3 ≤ 3*n by exact_mod_cast hn) ha hb
    apply le_of_mul_le_mul_right _ hp
    change (m:ℝ)*K ≤ 12*δ*unit 2 K*K
    calc
      _ ≤ 12*(δ*scale K) := hc.trans (by exact mul_le_mul_of_nonneg_left hu (by norm_num))
      _ = _ := by unfold scale loss unit; ring
  · intro A ha'
    have hh := cut_size (n:=n) (by change 1 ≤ K; omega) (le_refl _)
      ((cut_sandwich (by change 1 ≤ K; omega) (le_refl _)).1 ha')
    change (A.card:ℝ) ≤ (K:ℝ)^2/2+4*K at hh
    have hc : A.card ≤ K^2 := by
      apply (Nat.cast_le (α:=ℝ)).mp
      push_cast
      nlinarith
    have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < 2*a)).mpr (by simpa)
    rw [mul_comm]
    exact hc.trans_lt ((Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self m))

end RulerInterval.Relative.Fine
