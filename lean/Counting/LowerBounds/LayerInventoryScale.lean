import Counting.LowerBounds.LayerWidths

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

variable {D H p : ℝ}

def reserve (a b D p : ℝ) (K : ℕ) :=
  (radius a K:ℝ)^2*D - K*(shift b K:ℝ) - (cutoff K:ℝ)^2 -
    36*slack K*(K:ℝ)^2/p^2 - 1

theorem reserve_limit (ha : 0 ≤ a) (hb : 0 ≤ b) (D p : ℝ) :
    Tendsto (fun K => reserve a b D p K/((K:ℝ)*unit 2 K)) atTop (𝓝 (a^2*D-b)) := by
  have hm : Tendsto (fun K => 36*slack K*(K:ℝ)^2/p^2/((K:ℝ)*unit 2 K)) atTop (𝓝 0) := by
    have ht := (log_limit.inv_tendsto_atTop.const_mul 36).div_const (p^2)
    rw [mul_zero,zero_div] at ht
    apply ht.congr'
    filter_upwards [positive] with K hk
    obtain ⟨h1,h2⟩ := hk
    dsimp [slack,unit]
    by_cases hp : p = 0
    · simp [hp]
    field_simp
    ring
  have he := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.mul
    (unit_limit 2).inv_tendsto_atTop
  have ht := (((((square_limit ha).mul_const D).sub (shift_limit hb)).sub cutoff_square).sub hm).sub he
  rw [zero_mul,sub_zero,sub_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [positive] with K hk
  have hp := hk.1
  unfold reserve
  simp only [Pi.inv_apply,sub_div,one_div,mul_inv_rev]
  rw [mul_div_mul_left _ _ hp.ne']
  ring

theorem reserve_coarse (ha : 0 ≤ a) (hb : 0 ≤ b) (D p : ℝ) :
    Tendsto (fun K => reserve a b D p K/(K:ℝ)^2) atTop (𝓝 0) := by
  have ht := (reserve_limit ha hb D p).mul (log_limit.inv_tendsto_atTop.pow 2)
  norm_num at ht
  apply ht.congr'
  filter_upwards [positive] with K hk
  obtain ⟨h1,h2⟩ := hk
  dsimp [unit]
  field_simp
  ring

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.reserve_limit
#print axioms RulerInterval.Layers.Scale.reserve_coarse
