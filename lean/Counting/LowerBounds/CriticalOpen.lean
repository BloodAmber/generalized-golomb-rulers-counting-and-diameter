import Counting.LowerBounds.CriticalClosed
import Counting.LowerBounds.CriticalTarget

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

variable {v w : ℝ} {E : Set ℝ}
open scoped Classical

open Deletion
theorem open_lower (hf : Profile f s) (hE : IsOpen E) {x : ℝ} (hx : x ∈ E)
    (hn : 0 ≤ x) (hv : rateFn x < v) :
    ∀ᶠ n in atTop, (sets n f).card * exp (-v*size (layer 1 n)) ≤
      ((event f s n E).card:ℝ) := by
  have hc : Continuous rateFn := by unfold rateFn; fun_prop
  obtain ⟨y,hy,hyE,hyv⟩ := ((show ∀ᶠ y : ℝ in 𝓝[>] x, x < y from self_mem_nhdsWithin).and
    (((hE.eventually_mem hx).filter_mono nhdsWithin_le_nhds).and
      ((hc.continuousWithinAt (s:=Set.Ioi x)).eventually (gt_mem_nhds hv)))).exists
  let d := y-s/6
  have he : d+s/6=y := sub_add_cancel _ _
  have hd : 0 < d+s/6 := he.symm ▸ hn.trans_lt hy
  let m := fun n => target d (layer 1 n)
  have hh := layer_limit one_pos
  have hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d) :=
    (target_limit d).comp hh
  have ht := ((hm.sub (extra.comp hh)).add_const (s/6))
  rw [sub_zero,he] at ht
  have hp := Critical.point_probability hf hd hm
  rw [he] at hp
  filter_upwards [hh.eventually positive,ht.eventually (hE.mem_nhds hyE),
    hp.eventually (lt_mem_nhds (neg_lt_neg hyv)),hf.positive_fixed hd hm]
    with n hk hevent hprob hpos
  let K := layer 1 n
  have hs : fixed n f (m n) ⊆ event f s n E := by
    intro A ha
    obtain ⟨h1,h2⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨h1,?_⟩
    have heq : shifted s K A = gapDeficit K (m n)-((K:ℝ)*unit 2 K)⁻¹+s/6 := by
      unfold shifted deficit gapDeficit unit size
      rw [h2]
      push_cast
      have h3 : 0 < (K:ℝ) := hk.1
      have h4 : 0 < log K := hk.2
      field_simp
      ring
    change shifted s K A ∈ E
    rwa [heq]
  have hs' := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)
  apply le_trans _ hs'
  have htot := positive_count n f
  have hfix : 0 < ((fixed n f (m n)).card:ℝ) := Nat.cast_pos.mpr hpos.1
  have hsize : 0 < size (layer 1 n) := div_pos (sq_pos_of_pos hk.1) hk.2
  rw [mul_comm,← le_div_iff₀ htot,← le_log_iff_exp_le (div_pos hfix htot)]
  exact ((lt_div_iff₀ hsize).mp hprob).le

end RulerInterval.Critical
#print axioms RulerInterval.Critical.open_lower
