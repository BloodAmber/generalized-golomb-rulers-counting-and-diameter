import Counting.Complements.MatchResidual

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

def colPairs (i : ℕ) (C : List Word) : ℝ :=
  ∑ y : Fin C.length, (bit (decide ((C.get y).head? = some i)) : ℝ) *
    bit (decide ((C.get y).getLast? = some i))

lemma col_bound {a : ℕ} {A w : Word} {C : List Word} (h : Layout T i a A C w) :
    colPairs i C ≤ w.count i := by
  induction h with
  | nil => simp [colPairs]
  | @gap a b A L w C hb hr hl ht ih =>
    have he : colPairs i (L::C) =
        (bit (decide (L.head? = some i)) : ℝ) * bit (decide (L.getLast? = some i)) +
          colPairs i C := by
      exact Fin.sum_univ_succ (n:=C.length) (fun y : Fin (L::C).length =>
        (bit (decide (((L::C).get y).head? = some i)) : ℝ) *
          bit (decide (((L::C).get y).getLast? = some i)))
    rw [he,List.count_append,Nat.cast_add]
    apply add_le_add _ (ih.trans (by simp [List.count_cons]; split <;> norm_num))
    by_cases hx : L.head? = some i
    · have hp : 1 ≤ L.count i := List.count_pos_iff.mpr (List.mem_of_mem_head? hx)
      have hp' : (1:ℝ) ≤ L.count i := by exact_mod_cast hp
      simp only [bit,decide_eq_true_eq,if_pos hx]
      split <;> simp only [Nat.cast_one,Nat.cast_zero,one_mul] <;> linarith
    · simp [bit,hx]
  | shut _ _ _ _ ih => exact ih.trans (by simp [List.count_cons]; split <;> norm_num)

lemma col_overlap (hu : 2*(i+1) ≤ K+2) (u : Population K t) :
    Flags.both (labels (i+1) u).u (labels (i+1) u).v ≤ (i:ℝ) := by
  have h := col_bound (spec (i+1) u)
  obtain ⟨p,_⟩ := (mem_validWords_iff _ (sorted K t) _).mp (valid u)
  rw [List.count_append,p.count_eq,stock_count t (by omega)] at h
  simpa only [List.count_singleton,beq_iff_eq,if_neg (by omega : K+4 ≠ i+1),add_zero] using h
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.col_overlap
