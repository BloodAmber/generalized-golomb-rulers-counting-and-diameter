import Counting.Interval.MarkTiltTypical
import Counting.LowerBounds.LayerLocalPositive

noncomputable section
namespace RulerInterval.MarkTilt
open Finset Real Soft
variable {a t : ℝ} {n x y K : ℕ}

open Greedy Filter Layers.Scale
open scoped Topology
variable {c u : ℝ}

open Layers
variable {m : ℕ → ℕ} {d : ℝ}

lemma extra : Tendsto (fun K : ℕ => ((K:ℝ)*unit 2 K)⁻¹) atTop (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.mul
    (unit_limit 2).inv_tendsto_atTop
  simpa [Pi.inv_apply,mul_comm] using ht

lemma local_upper (hd : 0 < d)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d))
    (hc : 0 < c) (ht : π^2/6/c-(1-c)*d < t) :
    ∀ᶠ n in atTop, level n (m n) < t := by
  have hh := layer_limit one_pos
  have hm' := hm.sub (extra.comp hh)
  rw [sub_zero] at hm'
  have hx := ((correction_limit hc).comp hh).sub (hm'.const_mul (1-c))
  filter_upwards [hx.eventually (gt_mem_nhds ht),hh.eventually positive,
    hh.eventually (eventually_ge_atTop 4),local_positive hd hm,
    (log_limit.comp hh).eventually (eventually_ge_atTop 4),
    (log_limit.comp hh).eventually (eventually_ge_atTop (4/c))] with n h hp hk hpos hl hl'
  let K := layer 1 n
  let u := (1-c)*(gapDeficit K (m n)-((K:ℝ)*unit 2 K)⁻¹)
  change correction c K-u < t at h
  have hn := (layer_bracket one_pos n).2
  rw [one_mul] at hn
  have hu : 4 ≤ c*log K := by rw [mul_comm]; exact (div_le_iff₀ hc).mp hl'
  have hbad (A) (ha : A ∈ slice n (m n)) : u ≤ (1-c)*deficit K A := by
    apply le_of_eq
    unfold u deficit gapDeficit size unit
    rw [(mem_filter.mp ha).2]
    push_cast
    have h1 : 0 < (K:ℝ) := hp.1
    have h2 : 0 < log K := hp.2
    field_simp
    ring
  have hv := bound hc (Nat.ofNat_le_cast.mpr hk) hl hu hn _ (filter_subset _ _) hbad
  have hcard : 0 < ((slice n (m n)).card:ℝ) := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one hpos.1)
  have hlog := log_le_log hcard hv
  rw [log_exp] at hlog
  have hy : 0 < size K := div_pos (sq_pos_of_pos hp.1) hp.2
  change (log (countAt n (m n))-mainTerm 1 K)/size K < t
  rw [hpos.2,div_lt_iff₀ hy]
  linarith [mul_lt_mul_of_pos_right h hy]

end RulerInterval.MarkTilt
#print axioms RulerInterval.MarkTilt.local_upper
