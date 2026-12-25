import Counting.Complements.StableWord
import Mathlib.Data.Real.Sqrt

namespace ComplementPairs.Stage.Stable
open Adjacency Greedy
noncomputable section

theorem next_mass (z : ℂ) :
    mass 6 (validWords 5 [2,3,3,4]) z = 4*(1+z+z^2) := by
  let L := (validWords 5 [2,3,3,4]).map (fun l => (segSums l).count 6)
  have he : L = [1,0,2,2,0,1,1,0,2,2,0,1] := by
    unfold L
    simp only [validWords,validPerms]
    have h : mkOrder 5 [2,3,3,4] = [(2,0),(3,1),(3,2),(4,3)] := by
      simp [mkOrder,List.zipIdx_cons,List.filter_cons,mergeOrder]
    rw [h]
    simp [buildValid,validInsertions,insertAll,adjOkItemB,adjOkB,List.filter_cons,dedupList,segSums,prefixSums]
  have e : mass 6 (validWords 5 [2,3,3,4]) z = (L.map (fun i => z^i)).sum := by
    simp [mass,L,Function.comp_def]
  rw [e,he]
  simp
  ring

theorem next_nonreal :
    ∃ z : ℂ, 0 < z.im ∧ mass 6 (validWords 5 [2,3,3,4]) z = 0 := by
  refine ⟨⟨-1/2,Real.sqrt 3/2⟩,by change 0 < Real.sqrt 3/2; positivity,?_⟩
  rw [next_mass]
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  apply mul_eq_zero_of_right
  apply Complex.ext <;> simp [sq] <;> nlinarith

end
end ComplementPairs.Stage.Stable
#print axioms ComplementPairs.Stage.Stable.next_mass
#print axioms ComplementPairs.Stage.Stable.next_nonreal
