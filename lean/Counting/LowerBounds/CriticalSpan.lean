import Counting.Interval.CriticalBand

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}

def raised (b : ℝ) (K : ℕ) := K+shift b K

lemma raised_top (b : ℝ) : Tendsto (raised b) atTop atTop :=
  tendsto_atTop_mono (fun i => Nat.le_add_right i (shift b i)) tendsto_id

lemma raised_ratio (hb : 0 ≤ b) :
    Tendsto (fun K => (raised b K:ℝ)/K) atTop (𝓝 1) := by
  have ht := (coarse (wider (d:=1) (shift_limit hb))).const_add 1
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [positive] with K hk
  rw [raised,Nat.cast_add,add_div,div_self hk.1.ne']

lemma raised_log (hb : 0 ≤ b) :
    Tendsto (fun K => log (raised b K)/log K) atTop (𝓝 1) := by
  have hu := (raised_ratio hb).log one_ne_zero
  have ht := (hu.mul log_limit.inv_tendsto_atTop).const_add 1
  rw [log_one,zero_mul,add_zero] at ht
  apply ht.congr'
  filter_upwards [positive,(raised_top b).eventually positive] with K hk hj
  rw [Pi.inv_apply,log_div hj.1.ne' hk.1.ne',← div_eq_mul_inv,sub_div,div_self hk.2.ne']
  ring

lemma fits (hb : 0 ≤ b) (hr : b < -r/3) :
    ∀ᶠ K : ℕ in atTop, let J := raised b K
      factor r J*((J:ℝ)^3/3) ≤ (K:ℝ)^3/3 := by
  have ht := ((shift_limit hb).mul ((raised_log hb).pow 2)).div (raised_ratio hb) one_ne_zero
  rw [one_pow,mul_one,div_one] at ht
  filter_upwards [positive,(raised_top b).eventually positive,
    ht.eventually (gt_mem_nhds hr)] with K hk hj h
  let J := raised b K
  have hp := hk.1
  have hl := hk.2
  have hx : 0 < (J:ℝ) := hj.1
  have hy : 0 < log J := hj.2
  have he : (J:ℝ) = K+(shift b K:ℝ) := Nat.cast_add _ _
  have hs : (J:ℝ)-K ≤ -r/3*unit 2 J := by
    change (shift b K:ℝ)/unit 2 K*(log J/log K)^2/((J:ℝ)/K) < -r/3 at h
    rw [show (shift b K:ℝ)/unit 2 K*(log J/log K)^2/((J:ℝ)/K) =
          ((J:ℝ)-K)/unit 2 J by unfold unit; field_simp; rw [he]; ring] at h
    exact (div_lt_iff₀ (by unfold unit; positivity)).mp h |>.le
  have hu : factor r J*((J:ℝ)^3/3) =
      (J:ℝ)^3/3+r/3*unit 2 J*(J:ℝ)^2 := by
    unfold factor unit
    field_simp
    ring
  change factor r J*((J:ℝ)^3/3) ≤ _
  rw [hu]
  linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (J:ℝ)),
    mul_nonneg (sq_nonneg ((J:ℝ)-K)) (show 0 ≤ 2*(J:ℝ)+K by positivity)]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.fits
