import Counting.Interval.SoftEstimate
import Counting.LowerBounds.BlendScale

noncomputable section
namespace RulerInterval.Soft
open Finset Real
variable {a : ℝ} {n x y : ℕ}

open Greedy Filter

lemma refine_bound {K : ℕ} (hk : 4 ≤ (K:ℝ)) (hl : 6 ≤ log K)
    (hs : log K ^ 3 ≤ (K:ℝ)) (hn : (n:ℝ) ≤ ((K:ℝ)+1)^3/3) :
    log (sets n lmCap).card - mainTerm 1 K ≤
      (π^2/6)*((K:ℝ)^2/log K) + (36+π^2/2)*((K:ℝ)^2/(log K)^2) := by
  have hp : 0 < (K:ℝ) := by linarith
  have hL : 0 < log K := by linarith
  let β := log K/K
  have he : β*K = log K := div_mul_cancel₀ _ hp.ne'
  have ht := estimate hk (by linarith) (show β = 4*(β/4) by ring) he
    (by unfold β; positivity) hn
  have h1 : (K:ℝ)/β = (K:ℝ)^2/log K := by unfold β; field_simp; ring
  have h2 : 1/(β/4)^2 = 16*((K:ℝ)^2/(log K)^2) := by unfold β; field_simp; ring
  have h3 : (K:ℝ)*log K ≤ (K:ℝ)^2/(log K)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hs hp.le]
  have h4 : (K:ℝ)/(β-3/K) ≤ (K:ℝ)^2/log K + 6*((K:ℝ)^2/(log K)^2) := by
    have hz : 0 < log K-3 := by linarith
    unfold β
    rw [← sub_div]
    field_simp
    rw [div_le_div_iff₀ hz (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (K:ℝ)^2 * log K by positivity),mul_le_mul_of_nonneg_left hl (sq_nonneg (K:ℝ))]
  rw [show (K:ℝ)*(halfBasel/β) = halfBasel*(K/β) by ring,
    show (K:ℝ)*(halfBasel/(β-3/K)) = halfBasel*(K/(β-3/K)) by ring,h1] at ht
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ halfBasel by unfold halfBasel; positivity)
  unfold halfBasel at ht h5
  linarith only [ht,h5,h2,h3]

theorem third_bounds : ∀ᶠ n : ℕ in atTop, let K := layer 1 n
    (K:ℝ)^2/log K/800000 ≤ log (sets n lmCap).card - mainTerm 1 K ∧
    log (sets n lmCap).card - mainTerm 1 K ≤
      (π^2/6)*((K:ℝ)^2/log K) + (36+π^2/2)*((K:ℝ)^2/(log K)^2) := by
  have hh := layer_limit one_pos
  have hx := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hh
  filter_upwards [Blend.third_order,hh.eventually Blend.large_scale,
    hx.eventually (eventually_ge_atTop 4),
    (tendsto_log_atTop.comp hx).eventually (eventually_ge_atTop 6)] with n hd hb hk hl
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  let K := layer 1 n
  change 6 ≤ log K at hl
  change 1536*40000^5*(log K)^6 ≤ (K:ℝ) at hb
  have hs : log K ^ 3 ≤ (K:ℝ) := by
    have h : 1 ≤ log K ^ 3 := one_le_pow₀ (by linarith : 1 ≤ log K)
    nlinarith only [hb,h,sq_nonneg (log K ^ 3 - 1)]
  exact ⟨hd.1,refine_bound hk hl hs hn⟩

end RulerInterval.Soft
#print axioms RulerInterval.Soft.third_bounds
