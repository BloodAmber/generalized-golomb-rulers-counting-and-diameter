import Probability.Concentration.WindowTree

open Superlinear Greedy Adjacency Finset Real RulerScaling RulerConcentration
namespace WordMass
noncomputable section

theorem window_budget {k : ℕ} {m : ℕ → ℕ}
    (r : Regular (k+1) (fun i => (m i:ℝ)))
    (u : ℕ) {V η : ℝ} (hv : 0 < V) (he : 0 < η)
    {S : ℝ} (bound : S ≤ V)
    (L : List (List ℕ)) (nd : L.Nodup)
    (letters : ∀ g ∈ L, ∀ i ∈ g, i ∈ Icc 1 k)
    (n : ℕ) (depth : ∀ g ∈ L, g.length = n)
    (budget_le : ∀ g ∈ L, (g.map (startMean (k+1) (fun i => (m i:ℝ)) (k+1+u))).sum ≤ S)
    (large : ∀ g ∈ L, S + η*V <
        (fullWindows (k+1+u) g:ℝ)) :
    (L.map (stationaryMass k m)).sum ≤ exp (-(((1+η)*log (1+η)-η)*V/2)) := by
  let b := fun i => (m i:ℝ)
  let d := k+1+u
  let t := log (1+η)
  let cost := startMean (k+1) b d
  have ht : 0 < t := log_pos (by linarith)
  have hs : t ≤ η := by
    have h := log_le_sub_one_of_pos (show 0 < 1+η by positivity)
    unfold t
    linarith
  have hex : exp t-1 = η := by rw [show exp t = 1+η from exp_log (by positivity)]; ring
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  apply le_trans _ (bet_bound_depth r d ht.le L nd letters n depth)
  apply sum_compare
  intro g hg
  have hm (i) (hi : i ∈ g) : i ∈ Icc 1 (k+1-1) := letters g hg i hi
  have budget : (g.map cost).sum ≤ S := budget_le g hg
  have he' : S + η*V < (fullWindows d g:ℝ) := large g hg
  have hnn : 0 ≤ S := by
    apply le_trans _ budget
    apply List.sum_nonneg
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact r.start_nn d (hm i hi)
  have hne : g ≠ [] := by
    intro h
    rw [h] at he'
    simp only [fullWindows,Nat.cast_zero] at he'
    linarith [mul_pos he hv]
  have hlast : 0 ≤ cost (g.getLast hne) := r.start_nn d (hm _ (List.getLast_mem hne))
  have hbd : (g.dropLast.map cost).sum ≤ S := by
    have hadd := congrArg (fun l : List ℕ => (l.map cost).sum) (List.dropLast_append_getLast hne)
    simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at hadd
    linarith
  rw [bet,if_neg hne]
  refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le) ?_
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [exp_le_exp,energy,hex]
  change ((1+η)*t-η)*V/2 ≤ (t*(fullWindows d g:ℝ) + RulerScaling.residual (k+1) b d t g -
    η*(g.dropLast.map cost).sum)/2
  change S ≤ V at bound
  linarith [r.residual_nn d ht.le g hm,mul_le_mul_of_nonneg_left hbd he.le,
    mul_le_mul_of_nonneg_left he'.le ht.le,
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr bound)]

theorem window_tail {k : ℕ} {m : ℕ → ℕ}
    (r : Regular (k+1) (fun i => (m i:ℝ)))
    (u : ℕ) {V η : ℝ} (hv : 0 < V) (he : 0 < η)
    (bound : shortCost (k+1) (fun i => (m i:ℝ)) u ≤ V)
    (L : List (List ℕ)) (nd : L.Nodup)
    (legal : ∀ g ∈ L, g.Perm (inventoryList m k))
    (large : ∀ g ∈ L, shortCost (k+1) (fun i => (m i:ℝ)) u + η*V <
        (fullWindows (k+1+u) g:ℝ)) :
    (L.map (stationaryMass k m)).sum ≤ exp (-(((1+η)*log (1+η)-η)*V/2)) := by
  exact window_budget r u hv he bound L nd
    (fun g hg i hi => mem_Icc.mpr (mem_inventoryList_le _ ((legal g hg).mem_iff.mp hi)))
    (inventoryList m k).length (fun g hg => (legal g hg).length_eq)
    (fun g hg => (mean_inventory r (legal g hg) u).le) large

end
end WordMass
#print axioms WordMass.window_tail
#print axioms WordMass.window_budget
