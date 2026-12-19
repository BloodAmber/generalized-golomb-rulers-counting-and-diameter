import Counting.LowerBounds.DegreeEntropy

namespace RulerInterval
open Finset RulerScaling WordMass Real
noncomputable section
variable {K L : ℕ}
local notation "D" => Icc L K
local notation "P" => transitionKernel (K+1) (stockR K L)
local notation "M" => stationaryMass K (inventory K L)
local notation "d" => degree K L

local notation "B" => stockR K L
local notation "Z" => totalMass (K+1) B
local notation "F" => (fun i : ℕ => log (d i))

lemma prod_bound (hl : 1 ≤ L) (hu : L ≤ K) (g : List ℕ) (hg : ∀ i ∈ g, i ∈ D) :
    transProd (K+1) B g * exp (g.map F).sum ≤ K := by
  induction g with
  | nil =>
    simp only [transProd,List.map_nil,List.sum_nil,exp_zero,one_mul]
    exact_mod_cast hl.trans hu
  | cons x xs ih =>
    have hx := hg x (by simp)
    have hp := positive_degree hl hu hx
    rw [List.map_cons,List.sum_cons,exp_add,exp_log hp]
    cases xs with
    | nil =>
      simp only [transProd,List.map_nil,List.sum_nil,exp_zero,mul_one,one_mul]
      exact Nat.cast_le.mpr ((min_le_left _ _).trans (mem_Icc.mp hx).2)
    | cons y ys =>
      have hy := hg y (by simp)
      specialize ih (fun i hi => hg i (by simp [hi]))
      rw [transProd,kernel_eq hl hu (alphabet hl hx) (alphabet hl hy),mul_mul_mul_comm]
      split
      · rw [one_div,inv_mul_cancel₀ hp.ne',one_mul]
        exact ih
      · simp

lemma path_entropy (hl : 1 ≤ L) (hu : L ≤ K) {c : ℝ} (hc : 0 ≤ c)
    (g : List ℕ) (hg : ∀ i ∈ g, i ∈ D) (hw : Within K L c g) :
    M g * exp ((g.length:ℝ)*log K - c*((K:ℝ)*(K+1)/4+K*L)) ≤ K := by
  have hd := degree_loss hl hu
  have hf (i) (hi : i ∈ D) : 0 ≤ log K-log (d i) :=
    sub_nonneg.mpr (log_le_log (positive_degree hl hu hi)
      (Nat.cast_le.mpr ((min_le_left _ _).trans (mem_Icc.mp hi).2)))
  have h := (cost_le hg hw _ hf).trans (mul_le_mul_of_nonneg_left hd hc)
  have he : (g.map (fun i => log K-log (d i))).sum =
      (g.length:ℝ)*log K - (g.map F).sum := by
    clear h hw hg
    induction g with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
  rw [he] at h
  apply le_trans _ (prod_bound hl hu g hg)
  apply mul_le_mul _ (exp_le_exp.mpr (by linarith)) (exp_pos _).le (support hl hu g hg).1
  cases g with
  | nil => simp [stationaryMass,transProd]
  | cons x xs =>
    have hx := hg x (by simp)
    have hz : B x ≤ Z := by
      rw [← total_eq hl]
      exact single_le_sum (fun i _ => Nat.cast_nonneg _) hx
    rw [stationaryMass]
    exact mul_le_of_le_one_left (support hl hu _ hg).1
      ((div_le_one (total_pos hl hu)).mpr hz)

end
end RulerInterval
#print axioms RulerInterval.path_entropy
