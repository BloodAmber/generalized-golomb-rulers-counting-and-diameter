import Diameter.SmallExponent.ShiftLower
noncomputable section
namespace RulerGrid
open Real Filter Topology

def remainderRatio (p : ℝ) := (constant p - 1 - p * log p) / p

theorem remainder_lower {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    (1-2*p-p^2)/((p+1)*(p+2)) ≤ remainderRatio p := by
  have hf : 0 < triFactor p := by unfold triFactor; positivity
  have h := shift_lower hp hp' hp
  have hx : 0 < p^(p/(p+1))/(p+triFactor p) := by positivity
  have hl := (log_le_log hx h).trans (log_le_sub_one_of_pos (hx.trans_le h))
  rw [log_div (by positivity) (by positivity), log_rpow hp] at hl
  have hm := mul_le_mul_of_nonpos_right (div_le_self hp.le (by linarith : 1 ≤ p+1))
    (log_nonpos hp.le hp')
  have he : (1-2*p-p^2)/((p+1)*(p+2)) * p = 1-(p+triFactor p) := by
    unfold triFactor
    field_simp
    ring
  unfold remainderRatio
  rw [le_div_iff₀ hp, he]
  linarith [log_le_sub_one_of_pos (add_pos hp hf)]

theorem half_lower {y : ℝ} (hy : y < 1/2) :
    ∀ᶠ p in 𝓝[>] (0:ℝ), y < remainderRatio p := by
  have hc : ContinuousAt (fun p : ℝ => (1-2*p-p^2)/((p+1)*(p+2))) 0 := by
    fun_prop (disch := norm_num)
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [h.eventually (lt_mem_nhds (show y < (1-2*(0:ℝ)-0^2)/((0+1)*(0+2)) by
    norm_num; exact hy)), self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with p ha hb hd
  exact lt_of_lt_of_le ha (remainder_lower hb (le_of_lt hd))

end RulerGrid
#print axioms RulerGrid.half_lower
