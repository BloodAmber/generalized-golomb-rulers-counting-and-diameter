import Counting.Complements.MatchLocal

namespace SlotMatch
open Finset Equiv
open scoped BigOperators

def reorder {α : Type} (L : List α) (p : ∀ n, Shuffle n) :=
  List.ofFn (fun j : Fin L.length => L.get (p L.length j))

lemma reorder_perm {α : Type} (L : List α) (p : ∀ n, Shuffle n) :
    (reorder L p).Perm L := by
  have hfin : ((List.finRange L.length).map (p L.length)).Perm (List.finRange L.length) := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map (p L.length).injective)
      (List.nodup_finRange _)]
    intro x
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨(p L.length).symm x, by simp⟩
  have hmap := hfin.map L.get
  rw [List.map_map, ← List.ofFn_eq_map, ← List.ofFn_eq_map, List.ofFn_get] at hmap
  exact hmap

lemma reorder_inv {α : Type} (L : List α) (p : ∀ n, Shuffle n) :
    reorder (reorder L p) (fun n => (p n).symm) = L := by
  have hcast : ∀ {m n : ℕ} (h : m = n) (j : Fin m),
      ((p m).symm j).val = ((p n).symm (Fin.cast h j)).val := by
    rintro m _ rfl j
    rfl
  apply List.ext_getElem (by simp [reorder])
  intro i h1 h2
  simp only [reorder, List.getElem_ofFn, List.get_eq_getElem]
  congr 1
  refine (congrArg (fun j => ((p L.length) j).val) (Fin.ext (hcast List.length_ofFn _))).trans ?_
  simp

lemma reorder_score {α β : Type} (R : List α) (L : List β) (h : R.length = L.length)
    (f : α → β → ℕ) (p : ∀ n, Shuffle n) :
    (List.zipWith f R (reorder L p)).sum =
      ∑ i : Fin L.length, f (R.get (Fin.cast h.symm i)) (L.get (p L.length i)) := by
  have hzip : List.zipWith f R (reorder L p) =
      List.ofFn (fun i : Fin L.length => f (R.get (Fin.cast h.symm i)) (L.get (p L.length i))) := by
    apply List.ext_getElem
    · simp [reorder, h]
    · intro i h1 h2
      simp only [List.getElem_zipWith, List.getElem_ofFn, reorder, List.get_eq_getElem]
      rfl
  rw [hzip, List.ofFn_eq_map, Fin.sum_univ_def]

end SlotMatch
