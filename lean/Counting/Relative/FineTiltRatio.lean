import Counting.Relative.FineTiltUniform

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

theorem tilt_excess (hc : IsCompact E) (hv : 0 < v) (he : 0 < ε) :
    ∀ᶠ n in atTop, let K := layer 1 n
    ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S → LMTransfer.firstSpan (r+1) ≤ S → ∀ H : ℕ,
      6*(v+ε)*scale K ≤ H →
      0 < LMTransfer.N (r+1) S ∧
      (short H (r+1) S:ℝ)-LMTransfer.N (r+1) S ≤ LMTransfer.N (r+1) S*exp (-v*loss K) := by
  filter_upwards [tilt_uniform hc (half_pos he),uniform_feasible hc (half_pos he),
    (layer_limit one_pos).eventually Layers.Scale.positive] with n h hj hK
  intro K r hr S hs hfeas H hH
  obtain ⟨hx,ha,_⟩ := hj r hr S hs hfeas false
  have hm := in_support hx
  have hN : 0 < (LMTransfer.N (r+1) S:ℝ) := Nat.cast_pos.mpr hx
  have hB : 0 < loss K := div_pos (sq_pos_of_pos hK.1) hK.2
  have hl : 0 < log K := hK.2
  have hw : 0 < scale K := div_pos hB hl
  have hmin : ε/2*scale K ≤ H :=
    (mul_le_mul_of_nonneg_right (by linarith : ε/2 ≤ 6*(v+ε)) hw.le).trans hH
  refine ⟨hx,(h r hr S hs.1 hm H hmin).trans ?_⟩
  rw [← exp_log hN,← exp_add,exp_le_exp]
  change |(log (LMTransfer.N (r+1) S)-mainTerm 1 K)/loss K -
    (π^2/6-rateFn (depthAt n r))| < ε/2 at ha
  have hu := (lt_div_iff₀ hB).mp (lt_sub_iff_add_lt.mp (abs_lt.mp ha).1)
  have ht := mul_le_mul_of_nonneg_right hH hl.le
  rw [mul_assoc,scale,div_mul_cancel₀ _ hl.ne'] at ht
  linarith only [hu,ht]

theorem tilt_ratio (hc : IsCompact E) (hv : 0 < v) (he : 0 < ε) :
    ∀ᶠ n in atTop, let K := layer 1 n
    ∀ r, depthAt n r ∈ E → ∀ S, nearEnd n S → LMTransfer.firstSpan (r+1) ≤ S → ∀ H : ℕ,
      6*(v+ε)*scale K ≤ H →
      let m := r+1
      1 ≤ (short H m S:ℝ)/LMTransfer.N m S ∧
      (short H m S:ℝ)/LMTransfer.N m S ≤ 1+exp (-v*loss K) ∧
      |(short H m S:ℝ)/(2*(classesAt m S).card)-1| ≤ exp (-v*loss K) := by
  filter_upwards [feasible_mirror hc hv,tilt_excess hc hv he] with n h1 h2
  intro K r hr S hs hfeas H hH m
  obtain ⟨hx,hu⟩ := h2 r hr S hs hfeas H hH
  have hp' : 0 < (LMTransfer.N m S:ℝ) := Nat.cast_pos.mpr hx
  have heq : 2*((classesAt m S).card:ℝ) = (LMTransfer.N m S:ℝ)+LMTransfer.fixed m S := by
    exact_mod_cast (LMTransfer.orbit_size m S).symm
  have hpos : 0 < 2*((classesAt m S).card:ℝ) := by rw [heq]; positivity
  have hl : (LMTransfer.N m S:ℝ) ≤ short H m S := Nat.cast_le.mpr (exact_le H m S)
  have hb := h1 r hr S hs hfeas
  have hf := Nat.cast_nonneg (α:=ℝ) (LMTransfer.fixed m S)
  have ht := mul_nonneg hf (exp_pos (-v*loss K)).le
  refine ⟨(one_le_div hp').mpr hl,(div_le_iff₀ hp').mpr ?_,?_⟩
  · unfold m K at *
    linarith only [hu]
  rw [abs_le,le_sub_iff_add_le,le_div_iff₀ hpos,sub_le_iff_le_add,div_le_iff₀ hpos,heq]
  unfold m K at *
  constructor <;> linarith only [hu,hb,hl,hf,ht]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.tilt_ratio
