import Counting.Complements.RunLowRows

namespace RunContacts
open ComplementPairs.Stage Adjacency Finset
noncomputable section

def stock (h n : ℕ) := word (fun _ => 0 : Box h n) (allIdx h n)

open scoped Classical in
def family (h n : ℕ) := (stock h n).permutations.toFinset.filter (AdjOk (T h))

lemma mem (w : List ℕ) (h n : ℕ) :
    w ∈ family h n ↔ w.Perm (stock h n) ∧ AdjOk (T h) w := by
  classical
  simp [family,List.mem_permutations]

lemma positive {h n : ℕ} (x : Box h n) (l : List (Idx h n)) :
    ∀ z ∈ word x l, 0 < z := by
  have hb : ∀ z ∈ body x l, 0 < z := by
    induction l with
    | nil => simp [body]
    | cons a l ih =>
      simp only [body,List.forall_mem_cons]
      unfold T p c high
      split <;> simp <;> exact ih
  simp [word,T]
  exact hb

theorem adjacent_rank (h n : ℕ) :
    (stock h n).length = 8*(h*n)+1 ∧
    (∀ z ∈ stock h n, 0 < z) ∧
    (family h n).Nonempty ∧
    (contact (n:=n) (family h n) (L h) (R h)).rank = (n+1)^h := by
  have hw (x : Box h n) : word x (allIdx h n) ∈ family h n :=
    (mem _ _ _).mpr ⟨same _ _ _,valid _ _⟩
  refine ⟨?_,positive _ _,⟨_,hw (fun _ => 0)⟩,contact_rank _ _ _ ?_ ?_⟩
  · simp [stock,size,allIdx,Idx]
  · intro w hmem i
    have he := ((mem w h n).mp hmem).1.count_eq (high i)
    have hc : (stock h n).count (high i) = n := (rows (fun _ => 0 : Box h n) i).1
    rw [← hc,← he]
    exact capacity w i
  · intro x
    exact ⟨_,hw x,fun i => (rows x i).2⟩

end
end RunContacts
#print axioms RunContacts.adjacent_rank
