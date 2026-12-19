import Diameter.Grid.CellBracket
noncomputable section
namespace RulerGrid
open Real Filter Topology
variable {p M t : ℝ} {W G : ℕ}

lemma narrow (hp : 0 < p) (hm : 0 < M) (hw : 0 < W)
    (ht : 1 < t) (hM : M+5 ≤ t*M) (hW : (W+G:ℝ) ≤ t*W) :
    hi p M W G ≤ t^3*lo p M W := by
  have ht' := zero_lt_one.trans ht
  have hM' : 0 < M+5 := by positivity
  have ha : 1/M ≤ t*(1/(M+5)) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hm hM',one_mul]
    exact hM
  have hf : factor p M ≤ t*factor p (M+5) := by
    unfold factor
    apply (rpow_le_rpow (by positivity) ha (show 0 ≤ 1/(p+1) by positivity)).trans
    rw [mul_rpow ht'.le (by positivity)]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le ht.le
      ((div_le_iff₀ (by positivity)).mpr (by linarith))) (by positivity)
  have hc : coeff p M ≤ t^2*coeff p (M+5) := by
    have h := mul_le_mul hf ha (by positivity) (mul_pos ht' (factor_pos p hM')).le
    unfold coeff
    convert h using 1 <;> ring
  have ho := (show 0 < M/W by positivity).trans_le (optimum_bounds hw hm p).1
  have hcp : 0 < coeff p (M+5) := div_pos (factor_pos p hM') hM'
  unfold hi lo
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hc ho.le) hW
    (by positivity) (by positivity)).trans_eq
  ring

theorem choose_width (hp : 0 < p) (ht : 1 < t) :
    ∃ (M : ℝ) (W G : ℕ), 0 < M ∧ 0 < W ∧ 1 ≤ G ∧ M ≤ (G:ℝ)^p ∧
      hi p M W G ≤ t^3*lo p M W := by
  have ht' := sub_pos.mpr ht
  let M := 5/(t-1)
  have hm : 0 < M := by unfold M; positivity
  have hM : M+5 ≤ t*M := by
    have : M*(t-1) = 5 := div_mul_cancel₀ _ ht'.ne'
    linarith
  have hg := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨G,hG,hg'⟩ := ((eventually_ge_atTop 1).and
    (hg.eventually (eventually_ge_atTop M))).exists
  obtain ⟨W,hW⟩ := exists_nat_gt ((G:ℝ)/(t-1))
  have hw : 0 < W := Nat.cast_pos.mp ((show 0 ≤ (G:ℝ)/(t-1) by positivity).trans_lt hW)
  refine ⟨M,W,G,hm,hw,hG,hg',narrow hp hm hw ht hM ?_⟩
  linarith [(div_lt_iff₀ ht').mp hW]

end RulerGrid
#print axioms RulerGrid.choose_width
