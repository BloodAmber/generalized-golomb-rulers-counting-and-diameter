import Counting.LowerBounds.CriticalSpan

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}

open MarkTilt

lemma size_ratio (hb : 0 ≤ b) :
    Tendsto (fun K => size (raised b K)/size K) atTop (𝓝 1) := by
  have ht := ((raised_ratio hb).pow 2).div (raised_log hb) one_ne_zero
  rw [one_pow,div_one] at ht
  exact ht.congr fun K => by unfold size; rw [Pi.div_apply,div_pow,div_div_div_comm]

lemma move (hb : 0 ≤ b) (ht : t < b+s) :
    ∀ᶠ K : ℕ in atTop, mainTerm 1 K+t*size K <
      mainTerm 1 (raised b K)+s*size (raised b K) := by
  have ht' := ((shift_limit hb).mul ((log_limit.inv_tendsto_atTop.div_const 2).const_sub 1)).add
    ((size_ratio hb).const_mul s)
  rw [zero_div,sub_zero,mul_one,mul_one] at ht'
  filter_upwards [positive,log_limit.eventually (eventually_ge_atTop 1),
    ht'.eventually (lt_mem_nhds ht)] with K hk hl hh
  let J := raised b K
  have hp := hk.1
  have hy := hk.2
  have hx : 0 < size K := div_pos (sq_pos_of_pos hp) hy
  have he : (J:ℝ) = K+(shift b K:ℝ) := Nat.cast_add _ _
  have hv : log K ≤ log J := log_le_log hp (by rw [he]; simp)
  have hl' : 1 ≤ log K := hl
  change t < (shift b K:ℝ)/unit 2 K*(1-(log K)⁻¹/2)+s*(size J/size K) at hh
  have hm := mul_lt_mul_of_pos_right hh hx
  rw [add_mul,mul_assoc s,div_mul_cancel₀ _ hx.ne',
    show (shift b K:ℝ)/unit 2 K*(1-(log K)⁻¹/2)*size K =
      (shift b K:ℝ)*K*(log K-1/2) by unfold unit size; field_simp; ring] at hm
  change mainTerm 1 K+t*size K < mainTerm 1 J+s*size J
  unfold mainTerm
  have hw := mul_le_mul_of_nonneg_left hv (sq_nonneg (J:ℝ))
  rw [he] at hw ⊢
  linarith only [hm,hw,mul_nonneg (sq_nonneg (shift b K:ℝ)) (show 0 ≤ log K-1/2 by linarith)]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.move
