import Counting.Exact.ShortState

namespace LMTransfer
open Greedy ExactRuler Finset

def count (m : ℕ) : ℕ → ℕ → State → ℕ
  | 0, D, s => if D = 0 ∧ fits m s then 1 else 0
  | r+1, D, s => if fits m s then
      ∑ x ∈ Icc 1 D, count m r (D-x) (step m x s) else 0

def words (m : ℕ) : ℕ → ℕ → State → Finset (List ℕ)
  | 0, D, s => if D = 0 ∧ fits m s then {[]} else ∅
  | r+1, D, s => if fits m s then
      (Icc 1 D).biUnion fun x => (words m r (D-x) (step m x s)).image (List.cons x)
    else ∅

theorem count_eq (m r D : ℕ) (s : State) : count m r D s = (words m r D s).card := by
  induction r generalizing D s with
  | zero => rw [count,words]; split <;> simp
  | succ r ih =>
    rw [count,words]
    split
    · rw [card_biUnion]
      · refine sum_congr rfl fun x hx => ?_
        rw [ih,card_image_of_injective _ (by intro a b h; exact (List.cons.inj h).2)]
      · intro i _ j _ hij
        apply Finset.disjoint_left.mpr
        intro a ha hb
        obtain ⟨l,_,rfl⟩ := mem_image.mp ha
        obtain ⟨k,_,he⟩ := mem_image.mp hb
        exact hij (List.cons.inj he).1.symm
    · simp

end LMTransfer
#print axioms LMTransfer.count_eq
