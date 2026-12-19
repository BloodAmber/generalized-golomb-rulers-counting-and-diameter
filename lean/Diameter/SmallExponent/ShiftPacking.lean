import Diameter.SmallExponent.ShiftMoment
import Diameter.Grid.CellPacking
import Diameter.Grid.CellEdge
noncomputable section
namespace RulerGrid
open Real Filter Topology
variable {p M : ℝ} {T : ℕ}

variable {W : ℕ}
theorem packing_sharp (hw : 0 < W) (ht : 0 < T) (hp : 0 < p) (hm : 0 < M) :
    ((T:ℝ)*M)^2/((W+T:ℝ)*(T*(M+T*(T:ℝ)^p*triBudget p T))) ≤ optimum W p M := by
  have hB : 0 < triBudget p T := by unfold triBudget triFactor; positivity
  apply le_csInf (show (values W p M).Nonempty from ⟨_,singleton_value hw hm.le p⟩)
  rintro _ ⟨w,hf,he,rfl⟩
  let A := (T:ℝ)*(M+T*(T:ℝ)^p*triBudget p T)
  have ha : 0 < A := by unfold A; positivity
  have h1 := square_price hf T (T*M) A
  have h2 := square_sharp hf hp ht
  rw [he] at h1 h2
  change total W w (squareMass W T) ≤ A at h2
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ha
  change A*((T:ℝ)*M)^2 ≤ A*(cost W w*((W+T:ℝ)*A))
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg ((T:ℝ)*M))]

theorem edge_sharp (hp : 0 < p) (hp' : p ≤ 1) (hm : 0 < M) (ht : 0 < T) :
    coeff p (M+5)*M^2/(M/T+(T:ℝ)^p*triBudget p T) ≤ constant p := by
  obtain ⟨G,hg,hg'⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop M))).exists
  have h := ((tendsto_const_nhds (x:=(T:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_add 1
  rw [add_zero] at h
  let X := coeff p (M+5)*M^2/(M/T+(T:ℝ)^p*triBudget p T)
  have hl := (tendsto_const_nhds (x:=X)).div h one_ne_zero
  rw [div_one] at hl
  apply le_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0] with W hw
  apply le_trans _ (bounds hp hp' hw hm hg hg').1
  have hc : 0 < coeff p (M+5) := div_pos (factor_pos p (by positivity)) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (packing_sharp hw ht hp hm) hc.le) (Nat.cast_nonneg (α:=ℝ) W))
  apply le_of_eq
  have hB : 0 < triBudget p T := by unfold triBudget triFactor; positivity
  unfold X
  field_simp
  ring

end RulerGrid
#print axioms RulerGrid.edge_sharp
