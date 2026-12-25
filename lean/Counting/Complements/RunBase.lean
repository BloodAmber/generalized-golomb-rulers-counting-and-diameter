import Counting.Complements.RunLow
import Counting.Complements.RunHigh
import Counting.Complements.RunPool

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

def block (T i R B n : ℕ) (F : Test) :=
  if 2*i=T then highMean R B (fun r => F (B-r) (B-r) (B-r))
  else highMean R B (fun r => drawAll i B (R+B) n F 0 0 (B-r))

def localLaw (T i : ℕ) (w : List ℕ) :=
  block T i (room T i w) (w.count (T-i)) (w.count i)

lemma blank (T i R : ℕ) (F : Test) : block T i R 0 0 F = F 0 0 0 := by
  simp [block, highMean, weighted, runs, drawAll]

lemma room_same {T i a : ℕ} (hi : 0 < i) (h : i ≤ stage T a) (w : List ℕ) :
    room T i (a::w) = room T i w := by
  unfold stage at h
  simp [room,List.countP_cons,show ¬ a < i by omega,show ¬ T-i < a by omega]

lemma earlier_counts {T i : ℕ} {xs : List Item} (hl : 2*i ≤ T)
    (ho : ∀ y ∈ xs, stage T y.1 < i) :
    (xs.map Prod.fst).count i = 0 ∧ (xs.map Prod.fst).count (T-i) = 0 := by
  constructor <;> rw [List.count_eq_zero] <;> intro hm <;>
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm <;>
    have ht := ho y hy <;> unfold stage at ht <;> omega

lemma outside {T i : ℕ} {x : Item} {xs : List Item} (hi : 0 < i) (hl : 2*i ≤ T)
    (ho : Sorted T (x::xs)) (hne : i ≠ stage T x.1) (F : Test) :
    localLaw T i ((x::xs).map Prod.fst) F = localLaw T i (xs.map Prod.fst) F := by
  rcases lt_or_gt_of_ne hne with h|h
  · have hh := room_same hi h.le (xs.map Prod.fst)
    unfold stage at h
    simp [localLaw,hh,List.count_cons,show x.1 ≠ i by omega,show x.1 ≠ T-i by omega]
  · have ht : ∀ y ∈ xs, stage T y.1 < i :=
      fun y hy => lt_of_le_of_lt ((List.pairwise_cons.mp ho).1 y hy) h
    obtain ⟨h1,h2⟩ := earlier_counts hl ht
    unfold stage at h
    simp [localLaw,List.count_cons,h1,h2,show x.1 ≠ i by omega,
      show x.1 ≠ T-i by omega,blank]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.blank
#print axioms ComplementPairs.Stage.room_same
#print axioms ComplementPairs.Stage.earlier_counts
#print axioms ComplementPairs.Stage.outside
