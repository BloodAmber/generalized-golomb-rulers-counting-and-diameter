import Counting.Relative.FineSizeMirror
import Counting.Relative.FineCellStop

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

variable {r : ℕ}

variable {f : Reading}

theorem cell_ratio (hc : IsCompact E) (hf : precise f) :
    ∀ᶠ n in atTop, let K := layer 1 n
    ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S → LMTransfer.firstSpan (r+1) ≤ S →
      let H := cellStop f n r S
      let m := r+1
      1 ≤ (short H m S:ℝ)/LMTransfer.N m S ∧
      (short H m S:ℝ)/LMTransfer.N m S ≤ 1+exp (-scale K) ∧
      |(short H m S:ℝ)/(2*(classesAt m S).card)-1| ≤ exp (-scale K) := by
  have hh := layer_limit one_pos
  filter_upwards [cell_safe hf,cell_stop hc hf one_pos,feasible_mirror hc one_pos,
    uniform_feasible hc one_pos,(log_limit.comp hh).eventually (eventually_ge_atTop 1)]
    with n hsafe hstop h1 hj hlog
  intro K r hr S hs hfeas H m
  have hx := (hj r hr S hs hfeas false).1
  have hu := hsafe r S hs.1 hx H (hstop r hr S hs hfeas).1
  have hp' : 0 < (LMTransfer.N m S:ℝ) := Nat.cast_pos.mpr hx
  have heq : 2*((classesAt m S).card:ℝ) = (LMTransfer.N m S:ℝ)+LMTransfer.fixed m S := by
    exact_mod_cast (LMTransfer.orbit_size m S).symm
  have hpos : 0 < 2*((classesAt m S).card:ℝ) := by rw [heq]; positivity
  have hl : (LMTransfer.N m S:ℝ) ≤ short H m S := Nat.cast_le.mpr (exact_le H m S)
  change 1 ≤ log K at hlog
  have hB : 0 ≤ loss K := div_nonneg (sq_nonneg _) (by linarith)
  have hb : (LMTransfer.fixed m S:ℝ) ≤ LMTransfer.N m S * exp (-scale K) := by
    apply (h1 r hr S hs hfeas).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    change -1*loss K ≤ -scale K
    linarith [show scale K ≤ loss K from div_le_self hB hlog]
  have hf := Nat.cast_nonneg (α:=ℝ) (LMTransfer.fixed m S)
  have ht := mul_nonneg hf (exp_pos (-scale K)).le
  refine ⟨(one_le_div hp').mpr hl,(div_le_iff₀ hp').mpr ?_,?_⟩
  · unfold m K at *
    linarith only [hu]
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hpos,sub_le_iff_le_add,div_le_iff₀ hpos,heq]
  unfold m K at *
  constructor <;> linarith only [hu,hb,hl,hf,ht]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.cell_ratio
