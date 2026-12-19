import TiltStep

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
  let cost := fun y => 2*C/tailMass (k+1) b y
  have hA : 0 < A := scaleFactor_pos r.size r.pos r.strict
  have hc : 0 ≤ C := div_nonneg hv hA.le
  have hp (z) (hz : z ∈ Icc 1 k) : letterMass (k+1) b z ≤ C := by
    unfold C
    rw [le_div_iff₀ hA,mul_comm]
    exact peak z hz
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  apply le_trans _ (tilt_bound r hc hp hd ht L nd legal)
  apply sum_compare
  intro g hg
  have he := large g hg
  have hne : g ≠ [] := by
    intro hh
    rw [hh] at he
    simp [segSums] at he
    linarith
  have hper := (legal g hg).1
  have budget : (g.map cost).sum = 2*V := long_budget r hper V
  have hlast := mem_inventoryList_le _ (hper.mem_iff.mp (List.getLast_mem hne))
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

end
end WordMass
#print axioms WordMass.long_tail
