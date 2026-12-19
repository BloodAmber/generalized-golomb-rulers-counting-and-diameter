import Diameter.Scaling.UniformPeak
import Counting.Inventory.InventoryBridge

noncomputable section
open Finset Real Filter Topology RulerScaling InventoryCount
namespace InventoryBridge

variable {n : ℕ} {b : ℕ → ℕ} {V δ : ℝ}
local notation "B" => (fun i => (b i : ℝ))
local notation "A" => scaleFactor (n+2) B
local notation "M" => totalMass (n+2) B
local notation "W" => Adjacency.validWords (n+2) (Adjacency.inventoryList b (n+1))

lemma peak_mass (h : PeakBound n B V δ) : M ≤ ((n:ℝ)+1)*V := by
  have hT : 2 ≤ n+2 := by omega
  have hb (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ n+2-1) : 0 ≤ B i := Nat.cast_nonneg _
  unfold totalMass RulerScaling.prefixSum
  rw [show n+2-1=n+1 by omega]
  calc
    _ ≤ ∑ _i ∈ Icc 1 (n+1), V := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      have hp := h.peak i hl hu
      rw [scaleFactor_mul_letterMass hT h.pos h.strict hl hu] at hp
      have hh := normProfile_pos (T:=n+2) h.pos h.strict hl hu
      exact le_trans (le_div_self (Nat.cast_nonneg _) hh
        (normProfile_le_one hb h.pos h.strict hl hu)) hp
    _ = _ := by simp [Nat.card_Icc]

lemma peak_transfer (h : PeakBound n B V δ) (bad : List ℕ → Bool)
    {u : ℝ} (hu : 0 ≤ u)
    (hbad : (((W).filter bad).map (WordMass.stationaryMass (n+1) b)).sum ≤ u) :
    (((W).filter bad).length : ℝ) / (W).length ≤
      (((n:ℝ)+1)*V+1)^(n+3)*u := by
  let R := ((n:ℝ)+1)*V+1
  have hm : 0 ≤ M := by
    unfold totalMass RulerScaling.prefixSum
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hm' := peak_mass h
  have hr : M ≤ R := by unfold R; linarith
  have ha : A^2 ≤ R := h.sq.trans (le_add_of_nonneg_right zero_le_one)
  have hg (i : ℕ) (hi : i ∈ Icc 1 (n+1)) : (gapCount b (n+1) i : ℝ)+1 ≤ R := by
    obtain ⟨hl,hu'⟩ := mem_Icc.mp hi
    rw [gap_cast (n:=n+1) (h.pos i hl hu')]
    have hnn (j : ℕ) : 0 ≤ RulerScaling.prefixSum B j :=
      sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    exact add_le_add ((sub_le_self _ (hnn _)).trans ((sub_le_self _ (hnn _)).trans hm')) le_rfl
  have hprod : (∏ i ∈ Icc 1 (n+1), ((gapCount b (n+1) i : ℝ)+1)) ≤ R^(n+1) := by
    refine (prod_le_prod (fun _ _ => by positivity) hg).trans_eq ?_
    simp [Nat.card_Icc]
  refine (event_bound (b:=b) (n:=n+1) (by omega) h.pos h.strict bad).trans ?_
  refine (mul_le_mul_of_nonneg_left hbad (by positivity)).trans ?_
  apply mul_le_mul_of_nonneg_right _ hu
  have hr0 := hm.trans hr
  rw [show n+3=n+1+1+1 by omega,pow_succ R (n+1+1),pow_succ R (n+1)]
  exact mul_le_mul (mul_le_mul hprod ha (by positivity) (by positivity)) hr hm (by positivity)

#print axioms peak_transfer

lemma cost_bound {p C : ℝ} (hp : 1 < p) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop,
      (((n:ℝ)+1)*(C*(n:ℝ)^p)+1)^(n+3) ≤ exp (4*(p+2)*n*log n) := by
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*C+1))] with n hn hn'
  change 2*C+1 ≤ (n:ℝ) at hn'
  have hx : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 < (n:ℝ) := by linarith
  have hu : ((n:ℝ)+1)*(C*(n:ℝ)^p)+1 ≤ (n:ℝ)^(p+2) := by
    have h1 : ((n:ℝ)+1)*C+1 ≤ (n:ℝ)^2 := by nlinarith
    rw [Real.rpow_add hx0,Real.rpow_two]
    linarith [Real.one_le_rpow (by linarith : 1 ≤ (n:ℝ)) (by linarith : 0 ≤ p),
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx0.le p)]
  refine (pow_le_pow_left₀ (by positivity) hu (n+3)).trans ?_
  rw [rpow_def_of_pos hx0,← exp_nat_mul,exp_le_exp,Nat.cast_add,Nat.cast_ofNat]
  have hlog := log_nonneg (by linarith : 1 ≤ (n:ℝ))
  have hpos : 0 ≤ log n*(p+2) := mul_nonneg hlog (by linarith)
  linarith [mul_le_mul_of_nonneg_right (show (n:ℝ)+3 ≤ 4*n by linarith) hpos]

#print axioms cost_bound
end InventoryBridge
