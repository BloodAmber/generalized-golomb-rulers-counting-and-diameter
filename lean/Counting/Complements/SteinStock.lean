import Counting.Inventory.InventoryCount
import Foundations.ExactRuler
import Counting.Complements.StableInventory

namespace ComplementPairs.Stage.Threshold
open Finset Greedy Adjacency InventoryCount ExactRuler

theorem proposals_pos (K t : ℕ) : 0 < (validWords (K+2) (gaps K t)).length := by
  let B := stock lmCap (K+1) t
  have h := inventory_count_mul_eq_adjProduct (K+2) B (K+2)
  rw [adjProduct_inventoryList_eq_prod_descFactorial] at h
  rw [gaps,← stock_list]
  suffices aux : 0 < (validWords (K+2) (inventoryList B (K+2))).length * invFact B (K+2) from
    (by simp at aux; exact aux.1)
  rw [h]
  apply prod_pos
  intro i hi
  obtain ⟨hi,hu⟩ := mem_Icc.mp hi
  let d := K+1-i
  have hc : prefixSum B i ≤ compatCount (K+2) (inventoryList B (K+2)) i := by
    rw [compatCount,countP_inventoryList,prefixSum]
    have sub : (Icc 1 i).image (fun j => j+d) ⊆ Icc 1 (K+2) := by
        intro x hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        rw [mem_Icc] at hj ⊢
        unfold d
        omega
    refine le_trans ?_ (sum_le_sum_of_subset sub)
    rw [sum_image (by intro x _ y _ he; exact Nat.add_right_cancel he)]
    apply sum_le_sum
    intro j hj
    rw [mem_Icc] at hj
    simp only [decide_eq_true_eq,B,stock,lmCap]
    unfold d
    split_ifs <;> omega
  have eq : prefixSum B i = prefixSum B (i-1) + B i := by
    cases i with
    | zero => omega
    | succ n => simp only [prefixSum,Nat.add_sub_cancel,sum_Icc_succ_top (by omega : 1 ≤ n+1)]
  rw [eq] at hc
  rw [← prod_range_sub_eq_descFactorial]
  apply prod_pos
  intro j hj
  have := mem_range.mp hj
  unfold adjFactor
  split <;> omega

end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.proposals_pos
