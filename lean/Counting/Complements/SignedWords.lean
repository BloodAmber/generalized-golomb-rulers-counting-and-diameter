import Counting.Complements.SignedSentinel
import Diameter.Rejection.FilterLabels

namespace SignedCover
open Adjacency

lemma count_test {α : Type} (L : List α) (P : α → Bool) :
    (L.map (fun x => if P x then (1 : ℤ) else 0)).sum =
      ((L.filter P).length : ℤ) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    cases hx : P x <;> simp [List.filter,hx,add_comm]

theorem word_count (T : ℕ) {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·))
    (hne : ws ≠ []) (P : List ℕ → Bool) :
    signedSum ws (fun w => if adjOkB T w && P w then (1 : ℤ) else 0) =
    (((validWords T ws).filter P).length : ℤ) * multiplicityFact ws := by
  rw [sentinel _ hne,← Nat.cast_mul,← Sharpness.filter_labels T hs P]
  have he : ws.zipIdx.permutations.map (List.map Prod.fst) = ws.permutations := by
    rw [List.map_permutations,map_fst_zipIdx]
  rw [← he,List.map_map]
  let Q := fun p : List Item => adjOkItemB T p && P (p.map Prod.fst)
  change (ws.zipIdx.permutations.map (fun p => if Q p then (1 : ℤ) else 0)).sum = _
  rw [count_test]
  have h : (ws.zipIdx.permutations.filter Q).Perm
      ((validPerms T ws).filter (fun p => P (p.map Prod.fst))) := by
    refine (List.perm_ext_iff_of_nodup
      ((List.nodup_permutations _ (zipIdx_nodup ws 0)).filter _)
      ((nodup_validPerms _ _).filter _)).mpr ?_
    intro p
    simp only [List.mem_filter,List.mem_permutations,Q,Bool.and_eq_true,
      adjOkItemB_eq_true_iff,mem_validPerms_iff T hs,and_assoc]
  rw [h.length_eq]

end SignedCover
#print axioms SignedCover.word_count
