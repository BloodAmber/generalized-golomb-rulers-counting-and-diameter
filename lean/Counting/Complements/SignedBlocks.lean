import Counting.Complements.SignedFibre

namespace SignedCover
open Finset Adjacency
abbrev Token := List ℕ ⊕ ℕ

def mixed (b : List (List ℕ)) (l : List ℕ) : List Token :=
  b.map Sum.inl ++ l.map Sum.inr

local instance : BEq Token := ⟨fun x y => decide (x = y)⟩
local instance : LawfulBEq Token where
  eq_of_beq := by intro a b h; exact of_decide_eq_true h
  rfl := by intro a; exact decide_eq_true rfl

lemma mixed_copies (b : List (List ℕ)) (l : List ℕ) :
    copies (mixed b l) = copies b * multiplicityFact l := by
  induction b with
  | nil =>
    simp only [mixed,List.map_nil,List.nil_append,show copies ([] : List (List ℕ)) = 1 from rfl,one_mul]
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons,copies_cons,ih,multiplicityFact,
        List.count_map_of_injective _ _ Sum.inr_injective]
  | cons x b ih =>
    have hz : (l.map (Sum.inr : ℕ → Token)).count (.inl x) = 0 :=
      List.count_eq_zero_of_not_mem (by simp)
    change copies (.inl x :: mixed b l) = _
    rw [copies_cons,ih,copies_cons,mul_assoc]
    simp only [mixed,List.count_append,hz,add_zero,List.count_map_of_injective _ _ Sum.inl_injective]

variable {R : Type} [CommRing R]

theorem block_sum (b : List (List ℕ)) {l : List ℕ} (hl : l ≠ []) (f : List Token → R) :
    (∑ a ∈ b.permutations.toFinset, signedSum (mixed a l) f) =
    (b.length.factorial : R) * (multiplicityFact l : R) *
      ∑ t ∈ (mixed b l).permutations.toFinset, f t := by
  have he (a : List (List ℕ)) (ha : a ∈ b.permutations.toFinset) :
      signedSum (mixed a l) f =
      (copies b : R) * (multiplicityFact l : R) * ∑ t ∈ (mixed b l).permutations.toFinset, f t := by
    have hp := List.mem_permutations.mp (List.mem_toFinset.mp ha)
    have hm : (mixed a l).Perm (mixed b l) := (hp.map Sum.inl).append_right _
    have eq : (mixed a l).permutations.toFinset = (mixed b l).permutations.toFinset := by
      ext t
      simp only [List.mem_toFinset,List.mem_permutations]
      exact ⟨fun h => h.trans hm,fun h => h.trans hm.symm⟩
    rw [all_orders (by simp [mixed,hl] : mixed a l ≠ []),eq,mixed_copies,copies_perm hp,Nat.cast_mul]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,← factorial b,Nat.cast_mul]
  simp only [mul_assoc]

end SignedCover
#print axioms SignedCover.block_sum
