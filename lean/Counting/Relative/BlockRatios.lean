import Counting.Relative.BlockMirror
import Counting.Relative.BlockWindow

namespace RulerInterval.Relative.Fine
open Greedy Marks Layers Finset Real Filter Layers.Scale

theorem wide_ratios {q : ℕ → ℕ → ℝ} (hq : accurate q) :
    ∀ᶠ n in atTop, ∀ S, wide n S →
      1 ≤ (sumShort (stop q n) S S:ℝ)/directed S ∧
      (sumShort (stop q n) S S:ℝ)/directed S ≤ 1 + exp (-(scale (layer 1 n)/2)) ∧
      |(sumShort (stop q n) S S:ℝ)/(2*(atSpan S).ncard)-1| ≤
        exp (-(scale (layer 1 n)/2)) := by
  filter_upwards [wide_comparison,relative hq,half_pal] with n hc ht hp
  intro S hs
  obtain ⟨hs',hh,hv⟩ := hc S hs
  obtain ⟨hl,hu⟩ := slice_excess hs.1 (stop q n)
  have hd : 0 < (directed S:ℝ) := Nat.cast_pos.mpr (directed_pos hs')
  have he : (total (stop q n) n:ℝ) - intervals n ≤ intervals n * exp (-scale (layer 1 n)) := by
    unfold intervals
    linarith only [(div_le_iff₀ (Deletion.positive_count n lmCap)).mp ht.2]
  have hx := hu.trans (he.trans (mul_le_mul_of_nonneg_right hv (exp_pos _).le))
  rw [mul_assoc,← exp_add,show scale (layer 1 n)/2 + -scale (layer 1 n) =
    -(scale (layer 1 n)/2) by ring] at hx
  have hlow := Nat.cast_le (α:=ℝ) |>.mpr hl
  rw [one_le_div hd,div_le_iff₀ hd]
  refine ⟨hlow,by linarith only [hx],?_⟩
  have hpos : 0 < 2*((atSpan S).ncard:ℝ) := by rw [orbit_eq]; positivity
  have hz := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (symmetric S))
    (exp_pos (-(scale (layer 1 n)/2))).le
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hpos,sub_le_iff_le_add,div_le_iff₀ hpos,orbit_eq]
  constructor <;> linarith only [hx,hlow,hz,hp S hs.1 hh,Nat.cast_nonneg (α:=ℝ) (symmetric S)]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.wide_ratios
