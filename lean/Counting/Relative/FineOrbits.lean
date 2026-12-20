import Counting.Relative.FineDirected
import Counting.Relative.FineSymmetry

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}

variable {q : ℕ → ℕ → ℝ}

lemma orbit_eq (S : ℕ) :
    2*((atSpan S).ncard:ℝ) = (directed S:ℝ)+symmetric S := by
  rw [(orbits_bounded (m:=S) (S:=S) (fun hg => layer_le hg)).2]
  have h := exact_all S S
  rw [sum_add_distrib] at h
  unfold directed symmetric
  exact_mod_cast h

theorem orbit_ratio (hq : accurate q) :
    ∀ᶠ n in atTop, ∀ S, nearEnd n S →
    |(sumShort (stop q n) S S:ℝ)/(2*(atSpan S).ncard)-1| ≤
      exp (-(scale (layer 1 n)/2)) := by
  filter_upwards [comparison,directed_error hq,pal_error] with n hc he hp
  intro S hs
  have hd : 0 < (directed S:ℝ) := Nat.cast_pos.mpr (directed_pos (hc S hs).1)
  have hpos : 0 < 2*((atSpan S).ncard:ℝ) := by rw [orbit_eq]; positivity
  have hl := hp S hs
  have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (symmetric S))
    (exp_pos (-(scale (layer 1 n)/2))).le
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hpos,sub_le_iff_le_add,div_le_iff₀ hpos,orbit_eq]
  constructor <;> linarith [(he S hs).1,(he S hs).2,Nat.cast_nonneg (α:=ℝ) (symmetric S)]

lemma final_span : ∀ᶠ S in atTop, nearEnd (S+1) S := by
  have ht : Tendsto (fun S : ℕ => S+1) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [(window_limit.comp ((layer_limit one_pos).comp ht)).eventually
    (eventually_ge_atTop 2)] with S h
  change 2 ≤ window (layer 1 (S+1)) at h
  unfold nearEnd
  omega

theorem all_spans (hq : accurate q) :
    ∀ᶠ S in atTop,
    |(sumShort (stop q (S+1)) S S:ℝ)/(2*(atSpan S).ncard)-1| ≤
      exp (-(scale (layer 1 (S+1))/2)) := by
  have ht : Tendsto (fun S : ℕ => S+1) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [ht.eventually (orbit_ratio hq),final_span] with S h hs
  exact h S hs

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.orbit_ratio
#print axioms RulerInterval.Relative.Fine.all_spans
