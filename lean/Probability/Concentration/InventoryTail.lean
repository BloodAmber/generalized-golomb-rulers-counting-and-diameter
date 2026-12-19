import Probability.Concentration.TiltStep

open Greedy Adjacency Finset Real RulerScaling
namespace WordMass
noncomputable section

lemma sum_compare {α : Type} {u v : α → ℝ} {c : ℝ} (L : List α)
    (h : ∀ x ∈ L, u x * c ≤ v x) :
    (L.map u).sum * c ≤ (L.map v).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_mul]
    exact add_le_add (h _ (by simp)) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

theorem long_budget_tail {k : ℕ} {m : ℕ → ℕ}
    (r : Regular (k+1) (fun i => (m i:ℝ))) {C V : ℝ} (hc : 0 ≤ C)
    (hp : ∀ z ∈ Icc 1 k, letterMass (k+1) (fun i => (m i:ℝ)) z ≤ C)
    {d : ℕ} (hd : k < d) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u)
    (L : List (List ℕ)) (nd : L.Nodup)
    (letters : ∀ g ∈ L, ∀ i ∈ g, i ∈ Icc 1 k)
    (n : ℕ) (depth : ∀ g ∈ L, g.length = n)
    (adj : ∀ g ∈ L, AdjOk (k+1) g)
    (budget_le : ∀ g ∈ L, (g.map (fun y => 2*C/tailMass (k+1) (fun i => (m i:ℝ)) y)).sum ≤ 2*V)
    (large : ∀ g ∈ L, u ≤ ((segSums g).count d:ℝ)) :
    (L.map (stationaryMass k m)).sum ≤ exp (-(t*u - (exp t-1)*(2*V))) := by
  let b := fun i => (m i:ℝ)
  let cost := fun y => 2*C/tailMass (k+1) b y
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  apply le_trans _ (tilt_bound_depth r hc hp hd ht L nd letters n depth adj)
  apply sum_compare
  intro g hg
  have he := large g hg
  have hne : g ≠ [] := by
    intro hh
    rw [hh] at he
    simp [segSums] at he
    linarith
  have budget : (g.map cost).sum ≤ 2*V := budget_le g hg
  have hlast := mem_Icc.mp (letters g hg _ (List.getLast_mem hne))
  have hh : 0 ≤ cost (g.getLast hne) := div_nonneg (by positivity)
    (tailMass_pos r.size r.pos r.strict hlast.1 hlast.2).le
  have hbd : (g.dropLast.map cost).sum ≤ 2*V := by
    have hadd := congrArg (fun l : List ℕ => (l.map cost).sum) (List.dropLast_append_getLast hne)
    simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at hadd
    linarith
  rw [tilt,if_neg hne]
  refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le) ?_
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [exp_le_exp]
  exact sub_le_sub (mul_le_mul_of_nonneg_left he ht)
    (mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr (one_le_exp ht)))

theorem long_tail {k : ℕ} {m : ℕ → ℕ}
    (r : Regular (k+1) (fun i => (m i:ℝ))) {V : ℝ} (hv : 0 ≤ V)
    (peak : ∀ z ∈ Icc 1 k, scaleFactor (k+1) (fun i => (m i:ℝ)) *
      letterMass (k+1) (fun i => (m i:ℝ)) z ≤ V)
    {d : ℕ} (hd : k < d) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u)
    (L : List (List ℕ)) (nd : L.Nodup)
    (legal : ∀ g ∈ L, g.Perm (inventoryList m k) ∧ AdjOk (k+1) g)
    (large : ∀ g ∈ L, u ≤ ((segSums g).count d:ℝ)) :
    (L.map (stationaryMass k m)).sum ≤ exp (-(t*u - (exp t-1)*(2*V))) := by
  let b := fun i => (m i:ℝ)
  let A := scaleFactor (k+1) b
  let C := V/A
  have hA : 0 < A := scaleFactor_pos r.size r.pos r.strict
  have hc : 0 ≤ C := div_nonneg hv hA.le
  have hp (z) (hz : z ∈ Icc 1 k) : letterMass (k+1) b z ≤ C := by
    unfold C
    rw [le_div_iff₀ hA,mul_comm]
    exact peak z hz
  exact long_budget_tail r hc hp hd ht hu L nd
    (fun g hg i hi => mem_Icc.mpr (mem_inventoryList_le _ ((legal g hg).1.mem_iff.mp hi)))
    (inventoryList m k).length (fun g hg => (legal g hg).1.length_eq)
    (fun g hg => (legal g hg).2) (V:=V)
    (fun g hg => (long_budget r (legal g hg).1 V).le) large

end
end WordMass
#print axioms WordMass.long_tail
#print axioms WordMass.long_budget_tail
