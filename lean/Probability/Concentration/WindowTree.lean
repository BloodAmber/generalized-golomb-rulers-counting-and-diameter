import Probability.Concentration.WindowPotential
import Probability.Concentration.InventoryTail

open Superlinear Greedy Adjacency Finset Real RulerScaling
namespace WordMass
noncomputable section

def bet (k : ℕ) (m : ℕ → ℕ) (d : ℕ) (t : ℝ) (g : List ℕ) :=
  if g = [] then 1 else |stationaryMass k m g| *
    exp (energy (k+1) (fun i => (m i:ℝ)) d t g)

variable {k : ℕ} {m : ℕ → ℕ}
local notation "B" => (fun i => (m i:ℝ))
local notation "P" => transitionKernel (k+1) B
local notation "I" => Icc 1 k

theorem bet_bound_depth (r : Regular (k+1) B) (d : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (L : List (List ℕ)) (nd : L.Nodup)
    (letters : ∀ g ∈ L, ∀ i ∈ g, i ∈ I)
    (n : ℕ) (depth : ∀ g ∈ L, g.length = n) :
    (L.map (bet k m d t)).sum ≤ 1 := by
  have hn (g) : 0 ≤ bet k m d t g := by unfold bet; split <;> positivity
  change _ ≤ bet k m d t []
  refine PrefixTree.tree_bound I _ L nd letters hn ?_
    n depth
  intro p h
  obtain ⟨g,hg,hp⟩ := h
  induction p using List.reverseRecOn with
  | nil =>
    simpa [bet,energy,fullWindows,RulerScaling.residual,pending,tilt] using
      tilt_root m (Nat.lt_succ_self k) 0 (fun _ => 0)
  | append_singleton p y _ =>
    have hmem (i) (hi : i ∈ p++[y]) := letters g hg i (hp.subset hi)
    have hy := hmem y (by simp)
    have hle := r.energy_step d ht p y hmem
    apply le_trans _ (mul_le_of_le_one_right (hn (p++[y])) hle)
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    unfold bet
    rw [if_neg (by simp),if_neg (by simp),mass_snoc,abs_mul,abs_of_nonneg (r.pnn hy z),
      exp_sub]
    exact le_of_eq (by field_simp; ring)

theorem bet_bound (r : Regular (k+1) B) (d : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (L : List (List ℕ)) (nd : L.Nodup)
    (legal : ∀ g ∈ L, g.Perm (inventoryList m k)) :
    (L.map (bet k m d t)).sum ≤ 1 := by
  have letters (g) (hg : g ∈ L) (i) (hi : i ∈ g) : i ∈ I :=
    mem_Icc.mpr (mem_inventoryList_le _ ((legal _ hg).mem_iff.mp hi))
  exact bet_bound_depth r d ht L nd letters (inventoryList m k).length
    (fun g hg => (legal g hg).length_eq)

theorem mean_inventory (r : Regular (k+1) B) {g : List ℕ}
    (hg : g.Perm (inventoryList m k)) (u : ℕ) :
    (g.map (startMean (k+1) B (k+1+u))).sum = shortCost (k+1) B u := by
  rw [(hg.map _).sum_eq,inventory_sum,← r.score_sum]
  simp only [Nat.add_sub_cancel,startMean,lastMean,mul_sum,mul_assoc]

end
end WordMass
#print axioms WordMass.bet_bound
#print axioms WordMass.mean_inventory
#print axioms WordMass.bet_bound_depth
