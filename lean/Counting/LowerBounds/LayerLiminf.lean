import Counting.Interval.SoftRemainder
import Counting.LowerBounds.LayerApply

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

open Greedy
def normalized (n : ℕ) :=
  let K := layer 1 n
  (log (sets n lmCap).card - mainTerm 1 K)/((K:ℝ)^2/log K)

theorem fixed_grid (ha : 0 < a) (hn : 0 < N) (h : Tail N q) {t : ℝ}
    (ht : t < score N a q) : ∀ᶠ n in atTop, t < normalized n := by
  have hp : 0 ≤ spread N q := by
    unfold spread
    exact sum_nonneg fun i hi => mul_nonneg (by positivity) (h.pos _ (mem_range.mp hi)).le
  let b := 2*a^2*spread N q + (score N a q - t)/2
  have hd : 2*a^2*spread N q < b := by unfold b; linarith
  have hb : 0 ≤ b := le_trans (by positivity) hd.le
  have hs : t < a^2*spread N q - b + 2*a*ent N q := by
    unfold b
    unfold score at *
    unfold ent
    linarith
  have hm := (reserve_limit ha.le hb (spread N q) (q (N-1))).add
    (profit_limit ha hb hn (ent N q))
  have hh := layer_limit one_pos
  filter_upwards [hh.eventually positive,hh.eventually (construct ha hb hn h hd),
    hh.eventually (hm.eventually (lt_mem_nhds hs))] with n hk hf hu
  obtain ⟨h1,h2⟩ := layer_bracket one_pos n
  rw [one_mul] at h1 h2
  have h3 := hf n h1 h2
  let K := layer 1 n
  obtain ⟨hK,hL⟩ := hk
  change 0 < (K:ℝ) at hK
  change 0 < log K at hL
  let v := reserve a b (spread N q) (q (N-1)) K
  let w := profit N a b (ent N q) K
  have he : v/((K:ℝ)*unit 2 K)+w/((K:ℝ)*unit 1 K) =
      (v*log K+w)/((K:ℝ)^2/log K) := by
    unfold unit
    field_simp
    ring
  apply lt_of_lt_of_le (lt_of_lt_of_eq hu he)
  apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ (K:ℝ)^2/log K)
  change mainTerm 1 K + v*log K + w ≤ _ at h3
  linarith

theorem third_lower {t : ℝ} (ht : t < π^2/6) :
    ∀ᶠ n in atTop, t < normalized n := by
  obtain ⟨a,ha,hs⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and (grid_lower ht)).exists
  obtain ⟨N,hn,hN⟩ := ((eventually_gt_atTop 0).and hs).exists
  exact fixed_grid ha hn (grid_tail (le_of_lt ha)) hN

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.third_lower
