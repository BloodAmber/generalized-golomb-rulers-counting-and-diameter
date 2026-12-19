import Diameter.Grid.CellFinite
noncomputable section
namespace RulerGrid
open Real Finset Filter Topology Classical
variable {p q M R : ℝ} {W G : ℕ}

lemma power_model (hp : 0 < p) :
    Tendsto (fun i : ℕ => (↑⌊(i:ℝ)^p⌋₊:ℝ)/(i:ℝ)^p) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)

lemma bounds (hp : 0 < p) (hp' : p ≤ 1) (hw : 0 < W) (hm : 0 < M)
    (hg : 1 ≤ G) (hmg : M ≤ (G:ℝ)^p) :
    lo p M W ≤ constant p ∧ constant p ≤ hi p M W G :=
  certified hp hp' one_pos (f:=fun i => ⌊(i:ℝ)^p⌋₊) (power_model hp) hw hm hg hmg

lemma constant_pos (hp : 0 < p) (hp' : p ≤ 1) : 0 < constant p :=
  (lo_pos p (M:=1) one_pos (W:=1) one_pos).trans_le
    (bounds hp hp' one_pos one_pos (G:=1) le_rfl (by simp)).1

lemma compare_cost (hw : 0 < W) (hm : 0 < M) (hr : 0 < R)
    (hd : ∀ k ∈ Ico 1 W, (k:ℝ)^p ≤ R*(k:ℝ)^q) :
    R*optimum W q (M/R) ≤ optimum W p M := by
  apply le_csInf (show (values W p M).Nonempty from ⟨_,singleton_value hw hm.le p⟩)
  rintro _ ⟨w,hf,he,rfl⟩
  have ht : feasible W q R w := by
    refine ⟨hf.1,fun k hk => ?_⟩
    by_cases h : k < W
    · have hk' := mem_Ico.mpr (show 1 ≤ k ∧ k < W from ⟨hk,h⟩)
      exact ((finite_rows.mp hf).2 k hk').trans (hd k hk')
    have hz : total W w (fun P => (pairs P k:ℝ)) = 0 := by
      apply sum_eq_zero
      intro P hP
      change w P * (pairs P k:ℝ) = 0
      have hsub : P ⊆ range W := (mem_powerset.mp (mem_filter.mp hP).1)
      rw [beyond hsub (le_of_not_gt h),Nat.cast_zero,mul_zero]
    rw [hz]; positivity
  exact scaled_bound ht hr (div_pos hm hr) (by rw [he,mul_div_cancel₀ _ hr.ne'])

lemma row_comparison (hpq : p ≤ q) (hw : 0 < W) (hm : 0 < M) :
    optimum W q M ≤ optimum W p M ∧
    (W:ℝ)^(q-p)*optimum W p (M/(W:ℝ)^(q-p)) ≤ optimum W q M := by
  constructor
  · have h := compare_cost (p:=p) (q:=q) hw hm (R:=1) one_pos (by
      intro k hk
      rw [one_mul]
      exact rpow_le_rpow_of_exponent_le (by exact_mod_cast (mem_Ico.mp hk).1) hpq)
    simpa using h
  apply compare_cost hw hm (by positivity)
  intro k hk
  have hpos : 0 < k := (mem_Ico.mp hk).1
  have h := rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) k)
    (Nat.cast_le.mpr (mem_Ico.mp hk).2.le) (sub_nonneg.mpr hpq)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (k:ℝ)^p))
  rw [← rpow_add (by positivity),sub_add_cancel]

end RulerGrid
#print axioms RulerGrid.row_comparison
#print axioms RulerGrid.constant_pos
