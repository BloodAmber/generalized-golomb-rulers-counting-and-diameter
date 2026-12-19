import Probability.Euler.FreeCircuit
import Probability.Circuits.CircuitEstimate

noncomputable section
open Classical TourFiber LastExit Finset AllLayers
namespace LMGraph.Partition
variable {K t : ℕ} {C : Type} (hK : 2 ≤ K) (ht : t ≤ K) (P : Partition K t C)
variable [Fintype C]

include ht in
theorem probability_eq (m : ℕ) [NeZero m] (hm : m = K*(K+1)/2+t) :
    P.probability hK = cycles hK t 0 0 m := by
  rw [P.probability_trees hK ht]
  have g := congrArg (fun n : ℕ => (n:ℝ)) (single_circuit hK ht 0 0 m hm)
  simp only [Nat.cast_mul,Nat.cast_prod] at g
  have hd : 0 < ∏ v : Vertex K t, (count v : ℝ) :=
    prod_pos fun v _ => Nat.cast_pos.mpr (count_pos v)
  unfold cycles
  dsimp only
  rw [div_eq_div_iff hd.ne' (space_pos hK ht 0 0 m).ne']
  exact g.symm

include ht in
theorem independent {C' : Type} [Fintype C'] (Q : Partition K t C') :
    P.probability hK = Q.probability hK := by
  let m := K*(K+1)/2+t
  haveI : NeZero m := ⟨by unfold m; have : 2 ≤ K*(K+1) := (by nlinarith); omega⟩
  rw [P.probability_eq hK ht m rfl,Q.probability_eq hK ht m rfl]

include ht in
theorem uniform_error :
    |((K*(K+1)/2+t:ℕ):ℝ) * P.probability hK - 1| ≤ (19+6*Real.log K)/K := by
  let m := K*(K+1)/2+t
  haveI : NeZero m := ⟨by unfold m; have : 2 ≤ K*(K+1) := (by nlinarith); omega⟩
  rw [P.probability_eq hK ht m rfl]
  exact relative_error hK ht 0 0 m rfl

end LMGraph.Partition
#print axioms LMGraph.Partition.independent
#print axioms LMGraph.Partition.uniform_error
