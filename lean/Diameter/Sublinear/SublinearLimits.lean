import Diameter.Sublinear.SublinearGrid

noncomputable section
namespace Sublinear
open Real Filter Topology

variable {q c a : ℝ}

lemma mesh_error (hq : 0 < q) (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun n => (mesh q c a n:ℝ)^q/(radius q c n)^(q+1)) atTop (𝓝 0) := by
  refine ((mesh_power hq hc ha q).div_atTop (radius_top hq hc)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [rpow_add_one (radius_pos hq hc hn).ne',div_div]

def upperRatio (q c a : ℝ) (n : ℕ) :=
  c*((mesh q c a n:ℝ)^(q+1)/(q+1)+5*(mesh q c a n:ℝ)^q)/(radius q c n)^(q+1)

lemma upper_limit (hq : 0 < q) (hc : 0 < c) (ha : 0 < a) :
    Tendsto (upperRatio q c a) atTop (𝓝 (c*(a^(q+1)/(q+1)))) := by
  have h := (((mesh_power hq hc ha (q+1)).div_const (q+1)).add
    ((mesh_error hq hc ha).const_mul 5)).const_mul c
  simp only [mul_zero,add_zero] at h
  refine h.congr fun n => ?_
  unfold upperRatio
  ring

def lowerRatio (q c b E : ℝ) (n : ℕ) :=
  let K := (mesh q c 1 n:ℝ)
  (K*((n:ℝ)-1)-K*E-b*(K^(q+1)*(1/q-1/(q+1))+K^q))/(radius q c n)^(q+1)

lemma lower_limit (hq : 0 < q) (hc : 0 < c) (b E : ℝ) :
    Tendsto (lowerRatio q c b E) atTop (𝓝 (c/q-b*(1/q-1/(q+1)))) := by
  have h1 := mesh_ratio hq hc one_pos
  have h2 := mesh_power hq hc one_pos (q+1)
  have h3 := mesh_error hq hc one_pos
  have h4 := h1.div_atTop ((tendsto_rpow_atTop hq).comp (radius_top hq hc))
  have h := ((h1.mul_const (c/q)).sub (h4.mul_const (1+E))).sub
    (((h2.mul_const (1/q-1/(q+1))).add h3).const_mul b)
  simp only [one_rpow,one_mul,zero_mul,sub_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hr := radius_pos hq hc hn
  have hn' : (n:ℝ) = c/q*(radius q c n)^q := by
    rw [radius_pow hq hc]
    field_simp; ring
  unfold lowerRatio
  dsimp only [Function.comp_apply]
  rw [rpow_add_one hr.ne',hn']
  field_simp
  <;> ring

end Sublinear
#print axioms Sublinear.lower_limit
#print axioms Sublinear.upper_limit
