import Counting.Complements.SignedWords
import Mathlib.Logic.Equiv.List

namespace SignedCover
open Finset Adjacency
variable {β : Type} [DecidableEq β] [Encodable β]

def copies (xs : List β) := multiplicityFact (xs.map Encodable.encode)

omit [DecidableEq β] in
lemma copies_perm {xs ys : List β} (h : xs.Perm ys) : copies xs = copies ys :=
  multiplicityFact_perm (h.map _)

lemma copies_cons (x : β) (xs : List β) :
    copies (x::xs) = (xs.count x + 1) * copies xs := by
  simp only [copies,List.map_cons,multiplicityFact,
    List.count_map_of_injective _ _ Encodable.encode_injective]

lemma labelled_fibre (xs ys : List ℕ) (h : ys.Perm xs) :
    (xs.permutations.filter (fun l => decide (l = ys))).length = multiplicityFact xs := by
  have he : xs.zipIdx.permutations.map (List.map Prod.fst) = xs.permutations := by
    rw [List.map_permutations,map_fst_zipIdx]
  have hp : ys.Perm (xs.zipIdx.map Prod.fst) := by rwa [map_fst_zipIdx]
  have hn := zipIdx_nodup xs 0
  have e : (xs.zipIdx.permutations.filter (fun l => decide (l.map Prod.fst = ys))).Perm
      (liftWord xs.zipIdx ys) := by
    refine (List.perm_ext_iff_of_nodup
      ((List.nodup_permutations _ hn).filter _) (nodup_liftWord _ _ hn hp)).mpr ?_
    intro l
    simp only [List.mem_filter,List.mem_permutations,decide_eq_true_eq,mem_liftWord_iff _ _ hn hp]
  rw [← he,List.filter_map,List.length_map,← multiplicityFact_perm h,← length_liftWord _ _ hn hp]
  exact e.length_eq

theorem fibre (xs ys : List β) (h : ys.Perm xs) :
    (xs.permutations.filter (fun l => decide (l = ys))).length = copies xs := by
  have e := labelled_fibre _ _ (h.map Encodable.encode)
  rw [← List.map_permutations,List.filter_map,List.length_map] at e
  have hi := List.map_injective_iff.mpr (Encodable.encode_injective (α:=β))
  simpa only [Function.comp_def,hi.eq_iff] using e

theorem factorial (xs : List β) :
    xs.permutations.toFinset.card * copies xs = xs.length.factorial := by
  rw [← List.length_permutations,← List.sum_toFinset_count_eq_length,
    ← smul_eq_mul,← sum_const]
  refine sum_congr rfl fun ys hy => ?_
  have h := fibre xs ys (List.mem_permutations.mp (List.mem_toFinset.mp hy))
  simpa [List.count,List.countP_eq_length_filter,beq_iff_eq] using h.symm

theorem all_orders [Inhabited β] {R : Type} [CommRing R] {xs : List β} (hne : xs ≠ [])
    (f : List β → R) :
    signedSum xs f = (copies xs : R) * ∑ ys ∈ xs.permutations.toFinset, f ys := by
  rw [sentinel _ hne,Finset.sum_list_map_count,mul_sum]
  refine sum_congr rfl fun ys hy => ?_
  have h := fibre xs ys (List.mem_permutations.mp (List.mem_toFinset.mp hy))
  rw [nsmul_eq_mul,← h]
  simp only [List.count,List.countP_eq_length_filter]
  congr 4

end SignedCover
#print axioms SignedCover.factorial
#print axioms SignedCover.all_orders
