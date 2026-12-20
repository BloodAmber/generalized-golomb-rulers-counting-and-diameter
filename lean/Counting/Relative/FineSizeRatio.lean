import Counting.Relative.FineSizeMirror
import Counting.Relative.FineSizeExcess

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}
open Layers Marks
open scoped Classical
open MarkTilt
variable {r : ℕ → ℕ} {d ε v w : ℝ}
variable {E : Set ℝ}

theorem size_ratio (hc : IsCompact E) (hp : ∀ d ∈ E, 0 < d) (hv : 0 < v) (he : 0 < ε) :
    ∀ᶠ n in atTop, let K := layer 1 n
    ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S → ∀ H : ℕ,
      6*(rateFn (depthAt n r)+v+ε)*scale K ≤ H →
      let m := r+1
      1 ≤ (short H m S:ℝ)/LMTransfer.N m S ∧
      (short H m S:ℝ)/LMTransfer.N m S ≤ 1+exp (-v*loss K) ∧
      |(short H m S:ℝ)/(2*(classesAt m S).card)-1| ≤ exp (-v*loss K) := by
  filter_upwards [size_mirror hc hp hv,size_excess hc hp hv he] with n h1 h2
  intro K r hr S hs H hH m
  obtain ⟨hx,hu⟩ := h2 r hr S hs H hH
  have hp' : 0 < (LMTransfer.N m S:ℝ) := Nat.cast_pos.mpr hx
  have heq : 2*((classesAt m S).card:ℝ) = (LMTransfer.N m S:ℝ)+LMTransfer.fixed m S := by
    exact_mod_cast (LMTransfer.orbit_size m S).symm
  have hpos : 0 < 2*((classesAt m S).card:ℝ) := by rw [heq]; positivity
  have hl : (LMTransfer.N m S:ℝ) ≤ short H m S := Nat.cast_le.mpr (exact_le H m S)
  have hb := h1 r hr S hs
  have hf := Nat.cast_nonneg (α:=ℝ) (LMTransfer.fixed m S)
  have ht := mul_nonneg hf (exp_pos (-v*loss K)).le
  refine ⟨(one_le_div hp').mpr hl,(div_le_iff₀ hp').mpr ?_,?_⟩
  · unfold m K at *
    linarith only [hu]
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hpos,sub_le_iff_le_add,div_le_iff₀ hpos,heq]
  unfold m K at *
  constructor <;> linarith only [hu,hb,hl,hf,ht]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.size_ratio
