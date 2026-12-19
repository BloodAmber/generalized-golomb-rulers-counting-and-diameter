import Probability.Concentration.VisitTail
import Probability.Concentration.WindowTail

namespace RulerInterval
open Finset RulerScaling WordMass Real
noncomputable section
variable {K L : ℕ}
local notation "D" => Icc L K
local notation "P" => transitionKernel (K+1) (stockR K L)
local notation "M" => stationaryMass K (inventory K L)
local notation "d" => degree K L

open Adjacency Superlinear
local notation "B" => stockR K L

def Within (K L : ℕ) (c : ℝ) (g : List ℕ) : Prop :=
  (∀ i ∈ Icc L K, (g.count i:ℝ) ≤ c*degree K L i)

variable {g : List ℕ} {c : ℝ}

lemma cost_le (hg : ∀ i ∈ g, i ∈ D) (hw : Within K L c g)
    (f : ℕ → ℝ) (hf : ∀ i ∈ D, 0 ≤ f i) :
    (g.map f).sum ≤ c * ∑ i ∈ D, (d i:ℝ)*f i := by
  rw [by_count g hg,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw i hi) (hf i hi)

lemma short_budget (hl : 1 ≤ L) (hu : L ≤ K) (hc : 0 ≤ c)
    (hg : ∀ i ∈ g, i ∈ D) (hw : Within K L c g) (u : ℕ) :
    (g.map (startMean (K+1) B (K+1+u))).sum ≤ c*K := by
  let f := startMean (K+1) B (K+1+u)
  have hn (i) (hi : i ∈ D) : 0 ≤ f i :=
    (regular hl hu).start_nn _ (alphabet hl hi)
  apply le_trans (cost_le hg hw f hn)
  apply mul_le_mul_of_nonneg_left _ hc
  apply le_trans _ (short_cost hl hu u)
  have hm := mean_inventory (m:=inventory K L) (k:=K)
    (regular hl hu) (List.Perm.refl _) u
  rw [inventory_sum] at hm
  change (∑ i ∈ Icc 1 K, B i*f i) = shortCost (K+1) B u at hm
  rw [← hm]
  have hh : ∑ i ∈ D, B i*f i = ∑ i ∈ Icc 1 K, B i*f i := by
    refine sum_subset (fun _ hi => alphabet hl hi) ?_
    intro i _ hi
    simp [stockR,inventory,hi]
  rw [← hh]
  exact sum_le_sum fun i hi => by simp [stockR,inventory,hi]

lemma long_cost (hl : 1 ≤ L) (hu : L ≤ K) (hc : 0 ≤ c)
    (hg : ∀ i ∈ g, i ∈ D) (hw : Within K L c g) :
    (g.map (fun y => 2*1/tailMass (K+1) B y)).sum ≤ 2*(c*K) := by
  let f := fun y => 2*1/tailMass (K+1) B y
  have he (i) (hi : i ∈ D) : f i = 2/(d i:ℝ) := by
    unfold f
    rw [tail_eq hl hu (alphabet hl hi),mul_one]
  have hn (i) (hi : i ∈ D) : 0 ≤ f i := by rw [he i hi]; positivity
  apply le_trans (cost_le hg hw f hn)
  have hh (i) (hi : i ∈ D) : (d i:ℝ)*f i = 2 := by
    rw [he i hi,mul_div_cancel₀ _ (positive_degree hl hu hi).ne']
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,Nat.card_Icc]
  have ht : ((K+1-L:ℕ):ℝ) ≤ K := by exact_mod_cast (show K+1-L ≤ K by omega)
  nlinarith

end
end RulerInterval
#print axioms RulerInterval.short_budget
#print axioms RulerInterval.long_cost
