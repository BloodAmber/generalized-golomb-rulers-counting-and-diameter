import Counting.Relative.FineCellPass

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open LMScale (base base_large base_pow)
open Layers Marks MarkTilt
variable {K n H m S R : ℕ} {c d ε v : ℝ} {E : Set ℝ}

variable {r : ℕ}

variable {f : Reading}

theorem cell_stop (hc : IsCompact E)
    (hf : precise f) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S → LMTransfer.firstSpan (r+1) ≤ S →
      certified f n r S (cellStop f n r S) ∧
      (cellStop f n r S:ℝ)+1 ≤ ε*scale (layer 1 n) := by
  let a := min (ε/2) 1
  have ha : 0 < a := by unfold a; positivity
  have hh := layer_limit one_pos
  filter_upwards [cell_pass hc hf ha,hh.eventually (eventually_ge_atTop 3),
    (log_limit.comp hh).eventually (eventually_ge_atTop 1),
    (large_scale.comp hh).eventually (eventually_ge_atTop (4/ε))] with n ht hk hl hw
  intro r hr S hs hfeas
  let K := layer 1 n
  change 4/ε ≤ scale K at hw
  have h0 : 0 < scale K := lt_of_lt_of_le (by positivity) hw
  let J := ⌈a*scale K⌉₊
  have hJ : J ≤ n := by
    apply Nat.ceil_le.mpr
    apply (mul_le_of_le_one_left h0.le (min_le_right _ _)).trans
    apply le_trans _ (layer_bracket one_pos n).1
    change 1 ≤ log K at hl
    have hk' : (3:ℝ) ≤ K := by exact_mod_cast hk
    rw [scale,loss,div_div]
    apply (div_le_self (sq_nonneg _) (one_le_mul_of_one_le_of_one_le hl hl)).trans
    change (K:ℝ)^2 ≤ 1*(K:ℝ)^3/3
    nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg (K:ℝ))]
  have hpass := ht r hr S hs hfeas J (Nat.le_ceil _)
  have hx : ∃ H ≤ n, certified f n r S H := ⟨J,hJ,hpass⟩
  rw [cellStop,dif_pos hx]
  refine ⟨(Nat.find_spec hx).2,?_⟩
  have hle : (Nat.find hx:ℝ) ≤ J := Nat.cast_le.mpr (Nat.find_min' hx ⟨hJ,hpass⟩)
  have hlt : (J:ℝ) < a*scale K+1 := Nat.ceil_lt_add_one (by positivity)
  change (Nat.find hx:ℝ)+1 ≤ ε*scale K
  linarith [(div_le_iff₀ he).mp hw,
    mul_le_mul_of_nonneg_right (show a ≤ ε/2 from min_le_left _ _) h0.le]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.cell_stop
