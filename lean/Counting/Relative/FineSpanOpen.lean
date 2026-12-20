import Counting.Relative.FineSpanLaw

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

lemma in_support {b : Bool} (h : 0 < cell b m S) : m ≤ S := by
  have ht := h.trans_le (size_bracket (cell_size b m S)).1
  rw [LMTransfer.size] at ht
  obtain ⟨g,hg⟩ := card_pos.mp ht
  exact layer_le hg

theorem span_open (hE : IsOpen E) {x : ℝ} (hx : x ∈ E) (hn : 0 ≤ x) (hv : rateFn x < v) :
    ∀ᶠ n in atTop, ∀ S, nearEnd n S → ∀ b, exp (-v*loss (layer 1 n)) ≤ chance b n S E := by
  have hc : Continuous rateFn := by unfold rateFn; fun_prop
  obtain ⟨y,hy,hyE,hyv⟩ := ((show ∀ᶠ y : ℝ in 𝓝[>] x, x < y from self_mem_nhdsWithin).and
    (((hE.eventually_mem hx).filter_mono nhdsWithin_le_nhds).and
      ((hc.continuousWithinAt (s:=Set.Ioi x)).eventually (gt_mem_nhds hv)))).exists
  let r := fun n => Critical.target y (layer 1 n)
  have hh := layer_limit one_pos
  have hm : Tendsto (fun n => gapDeficit (layer 1 n) (r n)) atTop (𝓝 y) :=
    (Critical.target_limit y).comp hh
  have ht := shifted_size hm (j:=fun _ => 2) (by simpa [div_eq_mul_inv] using MarkTilt.extra.const_mul 2)
  filter_upwards [comparison,point (hn.trans_lt hy) hm (sub_pos.mpr hyv),
    ht.eventually (hE.eventually_mem hyE),hh.eventually Layers.Scale.positive] with n h hp hE' hk
  intro S hs b
  obtain ⟨h1,h2⟩ := hp S hs b
  have h3 : r n+1 ∈ sizes n S E := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (in_support h1)),hE'⟩
  have h4 := single_le_sum (f:=fun m => cell b m S) (fun _ _ => Nat.zero_le _) h3
  have hb := pop_pos b (h S hs).1
  apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr h4) hb.le)
  have hw : 0 < loss (layer 1 n) := div_pos (sq_pos_of_pos hk.1) hk.2
  rw [← le_log_iff_exp_le (div_pos (Nat.cast_pos.mpr h1) hb)]
  apply ((le_div_iff₀ hw).mp _)
  linarith only [(abs_lt.mp h2).1]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.span_open
