import Counting.Relative.EdgeScore
import Counting.Relative.FineSpanOpen
import Counting.Relative.FineSpanClosed

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open Layers Marks MarkTilt
variable {r : ℕ → ℕ} {ε : ℝ}

theorem edge_joint (hr : Tendsto (fun n => depthAt n (r n)) atTop (𝓝 0)) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ S, nearEnd n S → LMTransfer.firstSpan (r n+1) ≤ S → ∀ b : Bool,
      let x := cell b (r n+1) S
      0 < x ∧ |score n x| < ε ∧
        |log ((x:ℝ)/pop b S)/loss (layer 1 n) + π^2/6| < ε := by
  let z : ℝ := π^2/6
  have hz : 0 < z := by unfold z; positivity
  let v := max 0 (z-ε/2)
  have hv : v < z := max_lt hz (by linarith)
  obtain ⟨w,hw,hw'⟩ := exists_between hv
  have hc : Continuous rateFn := by unfold rateFn; fun_prop
  have heq : rateFn 0 = z := by
    unfold rateFn
    rw [Real.sqrt_zero]
    first | rw [sub_zero,Real.sq_sqrt hz.le] | rw [zero_sub,neg_sq,Real.sq_sqrt hz.le]
  let E := {d | w ≤ rateFn d}
  have hE : IsClosed E := isClosed_le continuous_const hc
  have ht := hc.continuousAt.tendsto.comp hr
  rw [heq] at ht
  filter_upwards [edge_lower hr (half_pos he),comparison,uniform_third (half_pos he),
    span_closed hE (le_max_left _ _) hw (fun _ h _ => h),
    ht.eventually (lt_mem_nhds hw'),(layer_limit one_pos).eventually Layers.Scale.positive]
    with n hl hcomp hpop hu hmem hk
  intro S hs hfeas b
  let x := cell b (r n+1) S
  obtain ⟨hx,hl'⟩ := hl S hfeas x (cell_size b _ _)
  have hp := pop_pos b (hcomp S hs).1
  have hm : r n+1 ∈ sizes n S E := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (in_support hx)),le_of_lt hmem⟩
  have hsum : x ≤ ∑ i ∈ sizes n S E, cell b i S :=
    single_le_sum (f:=fun i => cell b i S) (fun _ _ => Nat.zero_le _) hm
  have hb : (x:ℝ)/pop b S ≤ exp (-v*loss (layer 1 n)) :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsum) hp.le).trans (hu S hs b)
  have hloss : 0 < loss (layer 1 n) := div_pos (sq_pos_of_pos hk.1) hk.2
  have ht' := (div_le_iff₀ hloss).mpr ((log_le_iff_le_exp (by positivity : 0 < (x:ℝ)/pop b S)).mpr hb)
  have he' : log ((x:ℝ)/pop b S)/loss (layer 1 n) = score n x - score n (pop b S) := by
    rw [log_div (by positivity) hp.ne']
    unfold score
    rw [← sub_div,sub_sub_sub_cancel_right]
  rw [he'] at ht'
  have ha := hpop S hs _ (show (pop b S:ℝ) = directed S ∨ (pop b S:ℝ) = (atSpan S).ncard by cases b <;> simp [pop])
  change |score n (pop b S)-z| < ε/2 at ha
  have hv' : z-ε/2 ≤ v := le_max_right _ _
  change 0 < x ∧ |score n x| < ε ∧ |log ((x:ℝ)/pop b S)/loss (layer 1 n) + z| < ε
  rw [he',abs_lt,abs_lt]
  rw [abs_lt] at ha
  exact ⟨hx,by constructor <;> linarith,by constructor <;> linarith⟩

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.edge_joint
