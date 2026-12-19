import Diameter.Superlinear.DistanceUnion
import Diameter.Scaling.LongBudget

open Classical ExactRuler Filter RulerScaling Adjacency Finset Real
namespace Superlinear
noncomputable section

lemma diameter_bound {n : ℕ} {m : ℕ → ℕ} {V δ : ℝ}
    (q : PeakBound n (fun i => (m i:ℝ)) V δ) :
    ((inventoryList m (n+1)).sum:ℝ) ≤ ((n:ℝ)+1)*(((n:ℝ)+1)*V) := by
  have h := InventoryBridge.peak_mass q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  unfold totalMass RulerScaling.prefixSum
  rw [Nat.cast_list_sum,inventory_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_comm ((n:ℝ)+1)]
  have hh : i ≤ n+1 := (mem_Icc.mp hi).2
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (Nat.cast_nonneg _)

theorem distance_count {p C : ℝ} (hp : 1 < p) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ → ℕ) (δ : ℝ),
      PeakBound n (fun i => (m i:ℝ)) (C*(n:ℝ)^p) δ →
      ((Icc (n+2) (inventoryList m (n+1)).sum).card:ℝ) ≤ exp (4*(p+2)*n*log n) := by
  filter_upwards [InventoryBridge.cost_bound hp hc,
    (tendsto_rpow_atTop (show 0 < p by linarith) |>.comp tendsto_natCast_atTop_atTop
      |>.const_mul_atTop hc).eventually (eventually_ge_atTop 1)] with n hn hv
  intro m δ h
  change 1 ≤ C*(n:ℝ)^p at hv
  have hu := diameter_bound h
  let R := ((n:ℝ)+1)*(C*(n:ℝ)^p)+1
  have hh : (n:ℝ)+1 ≤ R := by
    unfold R
    nlinarith
  have hr : 1 ≤ R := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hj : (Icc (n+2) (inventoryList m (n+1)).sum).card ≤
      (inventoryList m (n+1)).sum := by rw [Nat.card_Icc]; omega
  refine le_trans (Nat.cast_le.mpr hj) (hu.trans (le_trans ?_ hn))
  calc
    _ ≤ R*R := mul_le_mul hh (by unfold R; linarith) (by positivity) (by linarith)
    _ = R^2 := (sq R).symm
    _ ≤ R^(n+3) := pow_le_pow_right₀ hr (by omega)

end
end Superlinear
#print axioms Superlinear.distance_count
