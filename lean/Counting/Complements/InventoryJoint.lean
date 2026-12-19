import Counting.Complements.ComplementLaw
import Counting.Inventory.InventoryCount

namespace ComplementPairs
open Adjacency Finset
noncomputable section

def population (K : ℕ) (b : ℕ → ℕ) (i : ℕ) :=
  1 + (∑ j ∈ Icc (K+1-i) K, b j) - ∑ j ∈ Icc 1 (i-1), b j

lemma population_eq {K i : ℕ} (hi : i ∈ Icc 1 K) (b : ℕ → ℕ) :
    pool (K+1) (inventoryList b K) i = population K b i := by
  have h := mem_Icc.mp hi
  unfold pool population compatCount
  rw [InventoryCount.countP_inventoryList,InventoryCount.countP_inventoryList]
  simp only [decide_eq_true_eq,← sum_filter]
  have h1 : (Icc 1 K).filter (fun j => j+i ≥ K+1) = Icc (K+1-i) K := by
    ext j; simp only [mem_filter,mem_Icc]; omega
  have h2 : (Icc 1 K).filter (fun j => j < i) = Icc 1 (i-1) := by
    ext j; simp only [mem_filter,mem_Icc]; omega
  rw [h1,h2]

theorem inventory_joint (K : ℕ) (b : ℕ → ℕ) {S : Finset ℕ}
    (hs : ∀ i ∈ S, 1 ≤ i ∧ 2*i<K+1)
    (hn : 0 < (validWords (K+1) (inventoryList b K)).length) (k : ℕ → ℕ) :
    let W := validWords (K+1) (inventoryList b K)
    ((W.filter (outcome (K+1) S k)).length:ℝ) / W.length =
      ∏ i ∈ S, draw (population K b i) (b (K+1-i)) (b i) (k i) := by
  intro W
  unfold W
  rw [joint_law (K+1) (fun i hi => (hs i hi).2) (inventoryList_sorted b K) hn k]
  apply prod_congr rfl
  intro i hi
  have := hs i hi
  rw [population_eq (mem_Icc.mpr (by omega)),inventoryList_count,inventoryList_count,
    if_pos (by omega),if_pos (by omega)]

end
end ComplementPairs
#print axioms ComplementPairs.inventory_joint
