import Counting.Complements.SignedRoot
import Mathlib.Data.List.FinRange

namespace SignedCover
open Equiv Equiv.Perm Finset
variable {β R : Type} [Inhabited β] [CommRing R]

abbrev Vertex (xs : List β) := Option (Fin xs.length)

def labels (xs : List β) : List (Vertex xs) := (List.finRange xs.length).map some

def value (xs : List β) (i : Vertex xs) := i.elim default xs.get

lemma decode (xs : List β) : (labels xs).map (value xs) = xs := by
  simp [labels,value,List.map_map,Function.comp_def,List.ofFn_eq_map]

def readOrder (xs : List β) (p : Perm (Vertex xs)) : List β :=
  ((p.toList none).tail).map (value xs)

noncomputable def signedSum (xs : List β) (f : List β → R) : R := by
  classical
  exact ∑ p ∈ covers (Vertex xs), f (readOrder xs p) *
    ((∑ S ∈ (p.cycleFactorsFinset.erase (p.cycleOf none)).powerset,
      ∏ q ∈ S, weight q : ℤ) : R)

/-- The sentinel fixes a cut. Repetitions in the input are still labeled. -/
theorem sentinel (xs : List β) (hne : xs ≠ []) (f : List β → R) :
    signedSum xs f = (xs.permutations.map f).sum := by
  classical
  have hn : (none::labels xs).Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp [labels],(List.nodup_finRange _).map (Option.some_injective _)⟩
  have ha : ∀ a, a ∈ none::labels xs := by
    intro a
    cases a <;> simp [labels]
  have hp : labels xs ≠ [] := by simp [labels,hne]
  unfold signedSum
  rw [order_sum hn ha hp (fun p => f (readOrder xs p))]
  have e : ((labels xs).permutations.map (List.map (value xs))) = xs.permutations := by
    rw [List.map_permutations, decode]
  rw [← e,List.map_map,← List.sum_toFinset _ (List.nodup_permutations _ (List.nodup_cons.mp hn).2)]
  refine sum_congr rfl fun l hl => ?_
  have h := rooted hn ha hp (List.mem_permutations.mp (List.mem_toFinset.mp hl))
  simp [readOrder,h.2.2]

end SignedCover
#print axioms SignedCover.sentinel
