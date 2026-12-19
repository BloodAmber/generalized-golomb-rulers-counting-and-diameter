import Diameter.Grid.CellDecay
import Diameter.Construction.CellTrim
import Diameter.Grid.CellValues
noncomputable section
namespace RulerGrid
open Real Filter Topology Sublinear
variable {p b c a : ℝ}
def unitScale (p c : ℝ) := radius (p+1) ((p+1)*c)
def side (p c a : ℝ) := mesh (p+1) ((p+1)*c) a
def volume (p b : ℝ) (h : ℕ) := b*h*(h:ℝ)^p
def ratio (f : ℕ → ℕ) (p c : ℝ) (n : ℕ) :=
  (minimumSpan f n:ℝ)/((n:ℝ)*unitScale p c n)

lemma volume_limit (hp : 0 < p) (hc : 0 < c) (ha : 0 < a) (b : ℝ) :
    Tendsto (fun n : ℕ => volume p b (side p c a n)/n) atTop
      (𝓝 (b/c*a^(p+1))) := by
  have hq : 0 < p+1 := by positivity
  have hqc := mul_pos hq hc
  refine ((mesh_power hq hqc ha (p+1)).const_mul (b/c)).congr' ?_
  filter_upwards [eventually_gt_atTop 0,(mesh_top hq hqc ha).eventually
    (eventually_gt_atTop 0)] with n hn hh
  unfold volume side
  rw [radius_pow hq hqc,rpow_add_one (by positivity)]
  field_simp
  <;> ring

lemma size_limit (hp : 0 < p) (hc : 0 < c) (ha : 0 < a) (b M E : ℝ) :
    Tendsto (fun n : ℕ => (volume p b (side p c a n)*M-E)/n) atTop
      (𝓝 (b/c*a^(p+1)*M)) := by
  have h := ((volume_limit hp hc ha b).mul_const M).sub
    ((tendsto_const_nhds (x:=E)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [sub_zero] at h
  exact h.congr fun _ => by ring

lemma diameter_limit (hp : 0 < p) (hc : 0 < c) (ha : 0 < a) (b L E W : ℝ) :
    Tendsto (fun n : ℕ => (volume p b (side p c a n)*L-E)*W*side p c a n/
      ((n:ℝ)*unitScale p c n)) atTop (𝓝 (b/c*a^(p+1)*L*W*a)) := by
  have hq : 0 < p+1 := by positivity
  have h := ((size_limit hp hc ha b L E).mul_const W).mul (mesh_ratio hq (mul_pos hq hc) ha)
  exact h.congr fun _ => by unfold unitScale side; ring

end RulerGrid
#print axioms RulerGrid.diameter_limit
