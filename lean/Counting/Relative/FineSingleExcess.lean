import Counting.Relative.FineJointUniform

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

lemma single_excess (hs : S < n) (hm : m ≤ S) (H : ℕ) :
    (short H m S:ℝ)-LMTransfer.N m S ≤ (total H n:ℝ)-intervals n := by
  apply le_trans _ (slice_excess hs H).2
  rw [sumShort,directed,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  exact single_le_sum (f:=fun i => (short H i S:ℝ)-LMTransfer.N i S)
    (fun i _ => sub_nonneg.mpr (Nat.cast_le.mpr (exact_le H i S)))
    (mem_range.mpr (Nat.lt_succ_of_le hm))

theorem single_bound (he : 0 < ε) :
    ∀ᶠ n in atTop, let K := layer 1 n
    ∀ H : ℕ, ε*scale K ≤ H → ∀ S < n, ∀ m ≤ S,
      (short H m S:ℝ)-LMTransfer.N m S ≤
        exp (mainTerm 1 K + (π^2/6+ε)*loss K - H*(log K/6)) := by
  have hh := layer_limit one_pos
  have ht := (Critical.rate_limit one_pos 0).add (log_limit.inv_tendsto_atTop.const_mul 2)
  rw [div_one,mul_zero,zero_div,add_zero,mul_zero,add_zero] at ht
  filter_upwards [pass he,hh.eventually control,hh.eventually (eventually_ge_atTop 30),
    (log_limit.comp hh).eventually (eventually_ge_atTop 12000000),
    hh.eventually (ht.eventually (gt_mem_nhds (show π^2/6 < π^2/6+ε by linarith)))]
    with n hh hc hk hl hr
  intro K H hH S hs m hm
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  apply (single_excess hs hm H).trans
  apply (total_bound hk hl hn (hh H hH).1 hc).trans
  have hp : 0 ≤ loss K := div_nonneg (sq_nonneg _) (by change 12000000 ≤ log K at hl; linarith)
  apply exp_le_exp.mpr
  rw [sub_le_sub_iff_right,add_le_add_iff_left]
  rw [div_eq_mul_inv (2:ℝ)]
  exact mul_le_mul_of_nonneg_right hr.le hp

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.single_bound
