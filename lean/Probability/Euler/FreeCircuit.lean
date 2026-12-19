import Probability.Circuits.GridCircuit
import Probability.Euler.SingleCircuit

noncomputable section
open Classical TourFiber LastExit Finset
namespace LMGraph

variable {K t : ℕ} {C : Type} (hK : 2 ≤ K) (ht : t ≤ K)

structure Partition (K t : ℕ) (C : Type) where
  key : Vertex K t → Vertex K t → C
  cross : ∀ {i j k l}, edge i j → edge k l → key i j = key k l →
    edge i l ∧ key i l = key i j

namespace Partition
variable (P : Partition K t C)

def grid : GridPartition (Vertex K t) C := ⟨edge,P.key,@P.cross,top hK t⟩
local notation "G" => P.grid hK
local notation "B" => graph hK t 0 0
def start : (G).Arc := ⟨(_, _),(B).loop⟩

include ht in
theorem balanced_positive : (G).BalancedPositive where
  balance := (paired hK 0 0 ht (B).baseMap).balanced
  positive := (paired hK 0 0 ht (B).baseMap).nonempty_out

include ht in
theorem degree_eq (v : Vertex K t) : (G).degree v = count v := by
  change Fintype.card {e : (B).Arc // e.val.1 = v} = _
  rw [← Nat.card_eq_fintype_card]
  exact out_degree hK ht 0 0 v

def probability : ℝ := (G).probability (P.start hK)

include ht in
theorem probability_trees [Fintype C] :
    P.probability hK = (Nat.card ((paired hK 0 0 ht (B).baseMap).InTree (top hK t)) : ℝ) /
      ∏ v : Vertex K t, (count v : ℝ) := by
  rw [probability, (G).probability_formula (P.balanced_positive hK ht) _ rfl]
  simp_rw [degree_eq hK ht P]
  rw [← base_trees hK ht 0 0]
  rfl

end Partition
end LMGraph
#print axioms LMGraph.Partition.probability_trees
