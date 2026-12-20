import Counting.Relative.FineOrbits

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}

lemma log_band : ∀ᶠ n in atTop, ∀ S, nearEnd n S →
    ∀ x : ℝ, x = directed S ∨ x = (atSpan S).ncard →
    |log x - log (intervals n)| ≤ scale (layer 1 n) := by
  filter_upwards [comparison,pal_error,
    (large_scale.comp (layer_limit one_pos)).eventually (eventually_ge_atTop (2*log 2))]
    with n hc hp hw
  intro S hs x hx
  obtain ⟨hS,h1,h2⟩ := hc S hs
  let W := scale (layer 1 n)
  change 2*log 2 ≤ W at hw
  have hw' : 0 ≤ W := by linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hd : 0 < (directed S:ℝ) := Nat.cast_pos.mpr (directed_pos hS)
  have h3 : (symmetric S:ℝ) ≤ directed S := (hp S hs).trans
    (mul_le_of_le_one_right hd.le (exp_le_one_iff.mpr (by change -(W/2) ≤ 0; linarith)))
  have ht : 0 < x ∧ x ≤ directed S ∧ (directed S:ℝ) ≤ 2*x := by
    rcases hx with rfl|rfl
    · exact ⟨hd,le_rfl,by linarith⟩
    have := Nat.cast_nonneg (α:=ℝ) (symmetric S)
    constructor
    · linarith [orbit_eq S]
    constructor <;> linarith [orbit_eq S]
  have hm := log_le_log ht.1 (ht.2.1.trans h1)
  have hl := log_le_log (hd.trans_le h1) h2
  rw [log_mul hd.ne' (exp_pos _).ne',log_exp] at hl
  have hu := log_le_log hd ht.2.2
  rw [log_mul (by norm_num) ht.1.ne'] at hu
  change log (intervals n) ≤ log (directed S) + W/2 at hl
  change |log x - log (intervals n)| ≤ W
  rw [abs_le]
  constructor <;> linarith

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.log_band
