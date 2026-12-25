import Counting.Relative.FineSharedStop

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

variable {r : ℕ}

variable {f : Reading}

theorem shared_ratio (hc : IsCompact E)
    (hf : precise f) (he : 0 < ε) :
    ∀ᶠ n in atTop, let K := layer 1 n
    let J := sharedStop E f n
    (J:ℝ)+1 ≤ ε*scale K ∧
    (tables n J:ℝ) ≤ exp (ε*loss K) ∧
    ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S → LMTransfer.firstSpan (r+1) ≤ S → ∀ H ≥ J,
      let m := r+1
      1 ≤ (short H m S:ℝ)/LMTransfer.N m S ∧
      (short H m S:ℝ)/LMTransfer.N m S ≤ 1+exp (-scale K) ∧
      |(short H m S:ℝ)/(2*(classesAt m S).card)-1| ≤ exp (-scale K) := by
  have hh := layer_limit one_pos
  filter_upwards [shared_stop hc hf he,shared_tables hc hf he,cell_ratio hc hf,
    feasible_mirror hc one_pos,uniform_feasible hc one_pos,
    (log_limit.comp hh).eventually (eventually_ge_atTop 1)]
    with n hstop ht hratio hmir hj hlog
  intro K J
  refine ⟨hstop,ht,?_⟩
  intro r hr S hs hfeas H hH m
  have hx := (hj r hr S hs hfeas false).1
  have hm := in_support hx
  have hmem : (r,S) ∈ requested E n := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr ((Nat.le_succ r).trans (hm) |>.trans_lt hs.1),mem_range.mpr hs.1⟩,hr,hs,hfeas⟩
  have hJ : cellStop f n r S ≤ J :=
    Finset.le_sup (f:=fun p : ℕ × ℕ => cellStop f n p.1 p.2) hmem
  have hT : (short H m S:ℝ) ≤ short (cellStop f n r S) m S :=
    Nat.cast_le.mpr (short_anti (hJ.trans hH) m S)
  have hl : (LMTransfer.N m S:ℝ) ≤ short H m S := Nat.cast_le.mpr (exact_le H m S)
  have hn : 0 < (LMTransfer.N m S:ℝ) := Nat.cast_pos.mpr hx
  have heq : 2*((classesAt m S).card:ℝ) = (LMTransfer.N m S:ℝ)+LMTransfer.fixed m S := by
    exact_mod_cast (LMTransfer.orbit_size m S).symm
  have hpos : 0 < 2*((classesAt m S).card:ℝ) := by rw [heq]; positivity
  obtain ⟨_,hu,ho⟩ := hratio r hr S hs hfeas
  refine ⟨(one_le_div hn).mpr hl,(div_le_div_of_nonneg_right hT hn.le).trans hu,
    abs_le.mpr ⟨?_,(sub_le_sub (div_le_div_of_nonneg_right hT hpos.le) le_rfl).trans (abs_le.mp ho).2⟩⟩
  change 1 ≤ log K at hlog
  have hB : 0 ≤ loss K := div_nonneg (sq_nonneg _) (by linarith)
  have hb : (LMTransfer.fixed m S:ℝ) ≤ LMTransfer.N m S * exp (-scale K) := by
    apply (hmir r hr S hs hfeas).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    change -1*loss K ≤ -scale K
    linarith [show scale K ≤ loss K from div_le_self hB hlog]
  rw [le_sub_iff_add_le,le_div_iff₀ hpos,heq]
  linarith only [hl,hb,show 0 ≤ (LMTransfer.fixed m S:ℝ)*exp (-scale K) by positivity]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.shared_ratio
