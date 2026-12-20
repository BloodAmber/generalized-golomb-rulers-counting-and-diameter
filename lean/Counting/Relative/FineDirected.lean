import Counting.Relative.FineCompare
import Counting.Relative.FineTables

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}

variable {q : ℕ → ℕ → ℝ}

theorem directed_error (hq : accurate q) :
    ∀ᶠ n in atTop, ∀ S, nearEnd n S →
    0 ≤ (sumShort (stop q n) S S:ℝ) - directed S ∧
    (sumShort (stop q n) S S:ℝ) - directed S ≤
      directed S * exp (-(scale (layer 1 n)/2)) := by
  filter_upwards [comparison,relative hq] with n hc ht
  intro S hs
  obtain ⟨hl,hu⟩ := slice_excess hs.1 (stop q n)
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr hl),hu.trans ?_⟩
  have hd := (div_le_iff₀ (Deletion.positive_count n lmCap)).mp ht.2
  have he : (total (stop q n) n:ℝ) - intervals n ≤ intervals n * exp (-scale (layer 1 n)) := by
    unfold intervals
    linarith only [hd]
  apply he.trans
  apply (mul_le_mul_of_nonneg_right (hc S hs).2.2 (exp_pos _).le).trans
  rw [mul_assoc,← exp_add]
  exact le_of_eq (by ring_nf)

theorem directed_ratio (hq : accurate q) :
    ∀ᶠ n in atTop, ∀ S, nearEnd n S →
    1 ≤ (sumShort (stop q n) S S:ℝ)/directed S ∧
    (sumShort (stop q n) S S:ℝ)/directed S ≤ 1 + exp (-(scale (layer 1 n)/2)) := by
  filter_upwards [comparison,directed_error hq] with n hc he
  intro S hs
  have hp : 0 < (directed S:ℝ) := Nat.cast_pos.mpr (directed_pos (hc S hs).1)
  rw [one_le_div hp,div_le_iff₀ hp]
  constructor <;> linarith [(he S hs).1,(he S hs).2]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.directed_ratio
