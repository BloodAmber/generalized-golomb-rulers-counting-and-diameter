import Counting.Relative.FineCompare
import Counting.Relative.MirrorCount

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}

lemma near_half : ∀ᶠ n in atTop, ∀ S, nearEnd n S → n ≤ 2*S := by
  filter_upwards [(log_limit.comp (layer_limit one_pos)).eventually (eventually_ge_atTop 2)]
    with n hl
  intro S hs
  have hw : window (layer 1 n) ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    exact (window_small (K:=layer 1 n) hl).1.trans (by simpa using (layer_bracket one_pos n).1)
  unfold nearEnd at hs
  omega

lemma pal_speed {u : ℝ} (hu0 : 0 < u) : ∀ᶠ n in atTop, ∀ S, nearEnd n S →
    (symmetric S:ℝ) ≤ directed S * exp (-u*loss (layer 1 n)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((mirror_fraction one_pos).and
    ((spanIndex_limit.eventually (eventually_ge_atTop 6)).and
    ((log_limit.comp spanIndex_limit).eventually (eventually_ge_atTop 44))))
  filter_upwards [near_half,eventually_ge_atTop (2*N),
    (log_limit.comp (layer_limit one_pos)).eventually (eventually_ge_atTop (2+u))] with n hh hn hl
  intro S hs
  have hn' := hh S hs
  obtain ⟨hm,hj,hu⟩ := hN S (by omega)
  let j := spanIndex S
  let K := layer 1 n
  have hj' : (6:ℝ) ≤ j := by exact_mod_cast hj
  have h : (K:ℝ) ≤ 3*j := by
    have ha : (K:ℝ)^3/3 ≤ n := by simpa [K] using (layer_bracket one_pos n).1
    have hb : (S:ℝ) ≤ ((j:ℝ)+3)^3/3 := (span_band (S:=S) (by omega)).2
    have hd : (n:ℝ) ≤ 2*S := by exact_mod_cast hn'
    by_contra! ht
    have hh' := pow_lt_pow_left₀ (show 2*((j:ℝ)+3) < K by linarith)
      (by positivity) (by decide : 3 ≠ 0)
    linarith [show 0 ≤ ((j:ℝ)+3)^3 by positivity]
  apply hm.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  change -mainTerm (1/2) j + 1*(j:ℝ)^2 ≤ -u*loss K
  change 2+u ≤ log K at hl
  have hp : 0 < log K := by linarith
  have hw : u*loss K ≤ (K:ℝ)^2 := by
    rw [loss,← mul_div_assoc,div_le_iff₀ hp,mul_comm u]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  change 44 ≤ log j at hu
  unfold mainTerm
  linarith [pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) K) h 2,
    mul_le_mul_of_nonneg_right hu (sq_nonneg (j:ℝ)),sq_nonneg (j:ℝ)]

lemma pal_error : ∀ᶠ n in atTop, ∀ S, nearEnd n S →
    (symmetric S:ℝ) ≤ directed S * exp (-(scale (layer 1 n)/2)) := by
  filter_upwards [pal_speed one_pos,
    (log_limit.comp (layer_limit one_pos)).eventually (eventually_ge_atTop 1)] with n h hl
  intro S hs
  apply (h S hs).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  let K := layer 1 n
  change 1 ≤ log K at hl
  have hp : 0 ≤ loss K := div_nonneg (sq_nonneg _) (by linarith)
  change -1*loss K ≤ -(loss K/log K/2)
  linarith [div_le_self hp hl]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.pal_error
#print axioms RulerInterval.Relative.Fine.pal_speed
