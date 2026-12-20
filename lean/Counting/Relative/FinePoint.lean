import Counting.Relative.FineJoint
import Counting.Relative.FineSpanThird

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}
open Layers Marks
open scoped Classical
open MarkTilt
variable {r : ℕ → ℕ} {d ε v w : ℝ}

def cell (b : Bool) (m S : ℕ) := if b then (classesAt m S).card else LMTransfer.N m S
def pop (b : Bool) (S : ℕ) := if b then (atSpan S).ncard else directed S

lemma cell_size (b : Bool) (m S : ℕ) : atSize m S (cell b m S) := by
  cases b <;> simp [cell,atSize]

lemma pop_pos (b : Bool) (hs : 2 ≤ S) : 0 < (pop b S:ℝ) := by
  have hd : 0 < (directed S:ℝ) := Nat.cast_pos.mpr (directed_pos hs)
  cases b
  · exact hd
  change 0 < ((atSpan S).ncard:ℝ)
  linarith [orbit_eq S,Nat.cast_nonneg (α:=ℝ) (symmetric S)]

theorem point (hd : 0 < d)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (r n)) atTop (𝓝 d)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S, nearEnd n S → ∀ b : Bool,
      0 < cell b (r n+1) S ∧
      |log ((cell b (r n+1) S:ℝ)/pop b S)/loss (layer 1 n) + rateFn d| < ε := by
  filter_upwards [joint hd hm (half_pos he),uniform_third (half_pos he),comparison] with n h1 h2 h3
  intro S hs b
  obtain ⟨hx,hx'⟩ := h1 S hs _ (cell_size b _ _)
  have hy := h2 S hs (pop b S) (by cases b <;> simp [pop])
  have hp := pop_pos b (h3 S hs).1
  refine ⟨hx,?_⟩
  rw [log_div (by positivity) hp.ne',show
    (log (cell b (r n+1) S)-log (pop b S))/loss (layer 1 n) =
      score n (cell b (r n+1) S) - score n (pop b S) by
        unfold score; rw [← sub_div,sub_sub_sub_cancel_right]]
  change |score n (pop b S)-π^2/6| < ε/2 at hy
  rw [abs_lt] at hx' hy ⊢
  unfold rateFn
  constructor <;> linarith [Real.sq_sqrt hd.le,Real.sq_sqrt (by positivity : 0 ≤ π^2/6)]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.point
