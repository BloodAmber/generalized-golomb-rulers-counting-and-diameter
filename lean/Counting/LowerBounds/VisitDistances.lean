import Counting.LowerBounds.VisitCost

namespace RulerInterval
open Finset RulerScaling WordMass Real
noncomputable section
variable {K L : ℕ}
local notation "D" => Icc L K
local notation "P" => transitionKernel (K+1) (stockR K L)
local notation "M" => stationaryMass K (inventory K L)
local notation "d" => degree K L

open Adjacency Superlinear Greedy

theorem distance_tail (hl : 1 ≤ L) (hu : L ≤ K)
    {c η : ℝ} (hc : 0 < c) (he : 0 < η)
    {a : ℕ} (ha : K < a) (n : ℕ)
    (S : List (List ℕ)) (nd : S.Nodup)
    (letters : ∀ g ∈ S, ∀ i ∈ g, i ∈ D)
    (depth : ∀ g ∈ S, g.length = n)
    (adj : ∀ g ∈ S, AdjOk (K+1) g)
    (cap : ∀ g ∈ S, Within K L c g)
    (bad : ∀ g ∈ S, (1+η)*c*a+1 < ((segSums g).count a:ℝ)) :
    (S.map M).sum ≤ exp (-(((1+η)*log (1+η)-η)*(c*K)/2)) := by
  have hK : 0 < (K:ℝ) := by exact_mod_cast hl.trans hu
  have hV := mul_pos hc hK
  have hlet (g) (hg : g ∈ S) (i) (hi : i ∈ g) :=
    alphabet hl (letters g hg i hi)
  have r := regular hl hu
  by_cases hs : a < 2*(K+1)
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ha
    refine window_budget (k:=K) (m:=inventory K L) r u hV he le_rfl S nd hlet n depth
      (fun g hg => short_budget hl hu hc.le (letters g hg) (cap g hg) u) ?_
    intro g hg
    have ht := count_full_windows (Nat.le_add_right (K+1) u) hs g (adj g hg)
      (fun i hi => Nat.lt_succ_of_le (mem_Icc.mp (hlet g hg i hi)).2)
    have hb := bad g hg
    have ht' : (((segSums g).count (K+1+u)):ℝ) ≤ (fullWindows (K+1+u) g:ℝ)+1 := by
      exact_mod_cast ht
    have hh : (K:ℝ) ≤ ((K+1+u:ℕ):ℝ) := by exact_mod_cast ha.le
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (1+η)*c by positivity)]
  · have ht := log_pos (show 1 < 1+η by linarith)
    have hv : 0 < (1+η)*(2*(c*K)) := by positivity
    apply le_trans (long_budget_tail (k:=K) (m:=inventory K L) r zero_le_one
      (peak hl hu) ha ht.le hv S nd hlet n depth adj (V:=c*K)
      (fun g hg => long_cost hl hu hc.le (letters g hg) (cap g hg)) ?_)
    · rw [exp_log (by positivity : 0 < 1+η),exp_le_exp]
      have hh : 0 ≤ (1+η)*log (1+η)-η := by linarith [log_rate he.le]
      linarith [mul_nonneg hh hV.le]
    · intro g hg
      have hh : 2*(K:ℝ) ≤ a := by exact_mod_cast (show 2*K ≤ a by omega)
      linarith [bad g hg,mul_le_mul_of_nonneg_left hh (show 0 ≤ (1+η)*c by positivity)]

end
end RulerInterval
#print axioms RulerInterval.distance_tail
