import Counting.Complements.SignedBlocks

namespace SignedCover
open Finset Adjacency
variable {R : Type} [CommRing R]

/-- The cut used to read off the tokens is independent of the ordinary
vertex used to enforce connectivity. -/
noncomputable def marked (xs : List Token) (r : Vertex xs) (f : List Token → R) : R := by
  classical
  exact ∑ p ∈ covers (Vertex xs), f (readOrder xs p) *
    ((∑ S ∈ (p.cycleFactorsFinset.erase (p.cycleOf r)).powerset,
      ∏ q ∈ S, weight q : ℤ) : R)

lemma marked_eq (xs : List Token) (r : Vertex xs) (f : List Token → R) :
    marked xs r f = signedSum xs f := by
  classical
  let w := fun p => f (readOrder xs p)
  have hf : ∀ p ∈ covers (Vertex xs), ∀ x, p x ≠ x := fun p hp => (mem_filter.mp hp).2
  exact (weighted r _ hf w).trans (weighted none _ hf w).symm

def firstLate (a : List (List ℕ)) (l : List ℕ) (hl : l ≠ []) : Vertex (mixed a l) :=
  some ⟨a.length,by simp [mixed,List.length_pos_of_ne_nil hl]⟩

/-- One distinguished block contains the sentinel. Its position in the
generation order can be chosen independently of all remaining labels. -/
theorem block_factor (b : List (List ℕ)) {l : List ℕ} (hl : l ≠ []) (f : List Token → R) :
    (∑ _i : Fin (b.length+1), ∑ a ∈ b.permutations.toFinset,
      marked (mixed a l) (firstLate a l hl) f) =
    ((b.length+1).factorial : R) * (multiplicityFact l : R) *
      ∑ t ∈ (mixed b l).permutations.toFinset, f t := by
  simp_rw [marked_eq]
  rw [block_sum _ hl, sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.factorial_succ,Nat.cast_mul]
  simp only [mul_assoc]

end SignedCover
#print axioms SignedCover.block_factor
