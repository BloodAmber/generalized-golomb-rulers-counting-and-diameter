import Diameter.SmallExponent.CellPowerBound
noncomputable section
namespace RulerGrid
open Real Finset Classical
variable {p : ℝ}

def triFactor (p : ℝ) := 2/((p+1)*(p+1+1))
def triBudget (p : ℝ) (T : ℕ) := triFactor p+2/(p+1)/T

lemma range_power (hp : 0 < p) (T : ℕ) :
    ∑ i ∈ range T, (i:ℝ)^p ≤ (T:ℝ)^(p+1)/(p+1) := by
  induction T with
  | zero => simp [zero_rpow (show p+1 ≠ 0 by positivity)]
  | succ T ih =>
    rw [sum_range_succ,Nat.cast_succ]
    apply (add_le_add_right ih _).trans
    have h := Sublinear.tangent_power hp (Nat.cast_nonneg (α:=ℝ) T)
      (show 0 ≤ (T:ℝ)+1 by positivity)
    rw [le_div_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith

lemma half_row (hp : 0 < p) {T u : ℕ} (hu : u < T) :
    (∑ v ∈ range T, if v < u then ((u-v:ℕ):ℝ)^p else 0) ≤
      (u:ℝ)^(p+1)/(p+1)+(u:ℝ)^p := by
  rw [← sum_filter,show (range T).filter (· < u) = range u by
    ext x; simp only [mem_filter,mem_range]; omega]
  apply le_trans _ (Sublinear.power_sum_bounds hp u).2
  apply le_of_eq
  apply sum_bij' (fun v _ => u-v) (fun v _ => u-v)
  · intro v hv
    simp only [mem_range,mem_Icc] at *
    omega
  · intro v hv
    simp only [mem_range,mem_Icc] at *
    omega
  · intro v hv
    simp only [mem_range] at hv
    omega
  · intro v hv
    simp only [mem_Icc] at hv
    omega
  · intros; rfl

lemma triangle_bound (hp : 0 < p) {T : ℕ} (ht : 0 < T) :
    2*(∑ u ∈ range T, ∑ v ∈ range T, if v < u then ((u-v:ℕ):ℝ)^p else 0)
      ≤ T*(T*(T:ℝ)^p*triBudget p T) := by
  have h := sum_le_sum (s:=range T) (fun u hu => half_row hp (mem_range.mp hu))
  rw [sum_add_distrib,← sum_div] at h
  have h' := h.trans (add_le_add
    (div_le_div_of_nonneg_right (range_power (show 0 < p+1 by positivity) T) (by positivity))
    (range_power hp T))
  apply (mul_le_mul_of_nonneg_left h' (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  unfold triBudget triFactor
  rw [rpow_add_one (by positivity : (T:ℝ) ≠ 0) (p+1),
    rpow_add_one (by positivity : (T:ℝ) ≠ 0) p]
  field_simp
  ring

end RulerGrid
#print axioms RulerGrid.triangle_bound
