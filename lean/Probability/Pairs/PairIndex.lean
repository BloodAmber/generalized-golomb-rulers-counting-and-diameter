import Probability.Pairs.PairPoisson

noncomputable section
namespace RulerInterval.Pairs
open Finset Marks
variable {K : ℕ}

lemma hits_eq (y z : Fin (K+1)) (g : List ℕ) :
    hits y g.reverse z = ∑ i ∈ range (g.length-1),
      if g[i]? = some (y.val+1) ∧ g[i+1]? = some (z.val+1) then 1 else 0 := by
  induction g using List.reverseRecOn with
  | nil => simp [hits]
  | append_singleton g x ih =>
    rw [List.reverse_append,List.reverse_singleton,List.singleton_append,hits,ih,
      List.length_append,List.length_singleton,Nat.add_sub_cancel]
    by_cases hg : g = []
    · simp [hg,starts]
    have hp : 0 < g.length := List.length_pos_iff.mpr hg
    conv_rhs => arg 1; rw [show g.length = (g.length-1)+1 by omega]
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [List.getElem?_append_left (by omega),List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_left (by omega),show g.length-1+1 = g.length by omega,
        List.getElem?_append_right le_rfl,Nat.sub_self]
      simp [starts,List.getLast?_eq_getElem?]

theorem point_hits (y z : Fin (K+1)) (A : Finset ℕ) (a : ℕ) (g : List ℕ)
    (h : points a g = sorted A) :
    hits y (revWord A) z = ∑ i ∈ range (g.length-1),
      if g[i]? = some (y.val+1) ∧ g[i+1]? = some (z.val+1) then 1 else 0 := by
  have hm : a ∈ sorted A := by rw [← h]; simp [points]
  have hn : A.Nonempty := ⟨a,(mem_sort (r := (· ≤ ·))).mp hm⟩
  have hu := Marks.unique _ _ ((code_spec hn).2.trans h.symm)
  rw [revWord,hu,hits_eq]

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.point_hits
