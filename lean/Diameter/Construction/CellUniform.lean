import Diameter.Construction.CellJitter
import Diameter.Grid.CellSensitivity
noncomputable section
namespace RulerGrid
open Real Finset Filter Topology
variable {h N : ℕ} {p M : ℝ}

theorem grid_cost (hh : 0 < h) (hn : 0 < N) (hp : 0 < p) (hp' : p ≤ 1)
    (hm : 0 < M) (he : M+1 = (h:ℝ)^(p+1)) :
    optimum (N*h) p M ≤ (M+1)/N := by
  haveI : NeZero h := ⟨hh.ne'⟩
  let b := (N:ℝ)/(M+1)
  have hb : 0 < b := by unfold b; positivity
  have he' : b*(M+1) = N := div_mul_cancel₀ _ (by positivity)
  have ha : b*h*(h:ℝ)^p = N := by
    rw [he,rpow_add_one (by positivity)] at he'
    linarith
  have hf : feasible (N*h) p b (gridWeights N h) := by
    refine ⟨fun _ _ => ?_,fun d hd => ?_⟩
    · unfold gridWeights avg
      positivity
    rw [grid_total]
    apply le_trans _ (grid_mean hh hp hp' hb ha hd)
    unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun σ _ => Nat.cast_le.mpr (pairs_mono (thin_sub _ _) _)
  have hl : b*M ≤ mass (N*h) (gridWeights N h) := by
    rw [mass,grid_total]
    apply le_trans _ (retained_mass hh hp hp' hb ha)
    linarith
  have hu := scaled_bound hf hb hm hl
  rw [cost,grid_total,avg_const] at hu
  unfold b at hu
  rwa [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_comm,
    ← le_div_iff₀ (by positivity)] at hu

lemma grid_width (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1)
    (hm : 0 < M) (he : M+1 = (h:ℝ)^(p+1)) :
    constant p ≤ coeff p M*(M+1)*h := by
  obtain ⟨G,hg,hg'⟩ := ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop M))).exists
  have ht := (tendsto_const_nhds (x:=(G:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim := (ht.const_add (h:ℝ)).const_mul (coeff p M*(M+1))
  rw [add_zero] at hlim
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hc : 0 < coeff p M := div_pos (factor_pos p hm) hm
  apply (bounds hp hp' (Nat.mul_pos hn hh) hm hg hg').2.trans
  unfold hi
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (grid_cost hh hn hp hp' hm he) hc.le) (show 0 ≤ (↑(N*h:ℕ)+G:ℝ) by positivity)).trans_eq
  rw [Nat.cast_mul]
  field_simp
  <;> ring

end RulerGrid
#print axioms RulerGrid.grid_width
