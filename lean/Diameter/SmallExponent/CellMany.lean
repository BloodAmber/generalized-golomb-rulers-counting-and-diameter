import Diameter.Grid.CellLayerLP
import Diameter.Grid.CellSensitivity
noncomputable section
namespace RulerGrid
open Real Finset Filter Topology
variable {h N m T : ℕ} {p a M : ℝ}

theorem many_cost (hp : 0 < p) (ha : 0 < a) (hm : 0 < m)
    (h1 : 2*p*m ≤ 1) (h2 : -p*log a*m ≤ 1/2)
    (hh : 0 < h) (hn : 0 < N) (ht : 2 ≤ T) (hat : a*h ≤ T)
    (hu : (T:ℝ)+1 ≤ 2*a*h)
    (hM : 0 < M) (he : M = (1-2*a*m)*(h:ℝ)^(p+1)/m) :
    optimum (N*h) p M ≤ (h:ℝ)^(p+1)/(m:ℝ)^2/N := by
  haveI : NeZero h := ⟨hh.ne'⟩
  have hf := many_feasible hp ha hm h1 h2 hh hn ht hat
  have hl := scaled_bound hf (by positivity) hM (by
    rw [mass,many_total N h m ht]
    apply le_trans _ (sparse_mass hh hn m T hu)
    rw [he,rpow_add_one (by positivity)]
    exact le_of_eq (by field_simp; ring))
  rw [cost,many_total N h m ht,avg_const,mul_comm,← le_div_iff₀ (by positivity)] at hl
  apply hl.trans_eq
  rw [rpow_add_one (by positivity)]
  field_simp
  <;> ring

theorem many_width (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < a) (hm : 0 < m)
    (h1 : 2*p*m ≤ 1) (h2 : -p*log a*m ≤ 1/2)
    (hh : 0 < h) (ht : 2 ≤ T) (hat : a*h ≤ T)
    (hu : (T:ℝ)+1 ≤ 2*a*h)
    (hM : 0 < M) (he : M = (1-2*a*m)*(h:ℝ)^(p+1)/m) :
    constant p ≤ coeff p M*((h:ℝ)^(p+1)/(m:ℝ)^2)*h := by
  obtain ⟨G,hg,hg'⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop M))).exists
  have ht' := (tendsto_const_nhds (x:=(G:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim := (ht'.const_add (h:ℝ)).const_mul (coeff p M*((h:ℝ)^(p+1)/(m:ℝ)^2))
  rw [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hc : 0 < coeff p M := div_pos (factor_pos p hM) hM
  apply (bounds hp hp' (Nat.mul_pos hn hh) hM hg hg').2.trans
  unfold hi
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (many_cost hp ha hm h1 h2 hh hn ht hat hu hM he) hc.le)
    (show 0 ≤ (↑(N*h:ℕ)+G:ℝ) by positivity)).trans_eq
  rw [Nat.cast_mul]
  field_simp
  <;> ring

end RulerGrid
#print axioms RulerGrid.many_width
