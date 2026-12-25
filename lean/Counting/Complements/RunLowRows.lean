import Counting.Complements.RunBlocksLow

namespace RunContacts
open ComplementPairs.Stage Adjacency Finset
variable {h n : ℕ}

lemma both (x : Box h n) (i : Fin h) (l : List (Idx h n)) :
    L h (word x l) i = 2*(l.filter fun a => decide (a.1 = i ∧ a.2.val < (x i).val)).length ∧
    L h (word x l) i + R h (word x l) i = 2*(word x l).count (high i) := by
  have ht : T h ≠ high i := by unfold T high; omega
  have hp : p h ≠ high i := by unfold p high; omega
  have hc : c h ≠ high i := by unfold c high; omega
  have ht1 : T h ≠ p h := by unfold T p; omega
  have ht2 : T h ≠ c h := by unfold T c; omega
  have hpc : p h ≠ c h := by unfold p c; omega
  have hi (j : Fin h) : high j = high i ↔ j = i := by unfold high; omega
  simp_rw [(contacts _ _).1,(contacts _ _).2,high_count]
  induction l with
  | nil => simp [word,body,edges]
  | cons a l ih =>
    rcases a with ⟨j,k⟩
    by_cases hij : j = i
    · subst j
      by_cases hk : k.val < (x i).val <;>
        simp [word,body,hk,edges,ht,hp,hc,ht1,ht2,hpc,Ne.symm hpc] at * <;> omega
    · by_cases hk : k.val < (x j).val <;>
        simp [word,body,hk,edges,ht,hp,hc,ht1,ht2,hpc,Ne.symm hpc,hi,hij] at * <;> omega

noncomputable def allIdx (h n : ℕ) : List (Idx h n) := univ.toList

lemma card_length (f : Idx h n → Bool) :
    ((allIdx h n).filter f).length = (univ.filter fun a => f a).card := by
  unfold allIdx
  rw [← List.toFinset_card_of_nodup ((nodup_toList univ).filter f)]
  simp [List.toFinset_filter]

lemma rows (x : Box h n) (i : Fin h) :
    (word x (allIdx h n)).count (high i) = n ∧
    L h (word x (allIdx h n)) i = 2*(x i).val ∧
    R h (word x (allIdx h n)) i = 2*(n-(x i).val) := by
  have hs : (word x (allIdx h n)).count (high i) = n := by
    rw [high_count,card_length]
    have eq : (univ.filter fun a : Idx h n => a.1 == i) =
        ({i} : Finset (Fin h)) ×ˢ (univ : Finset (Fin n)) := by
          ext ⟨j,k⟩
          simp only [mem_product,mem_filter,mem_univ,mem_singleton,beq_iff_eq,true_and,and_true]
    rw [eq]; simp
  obtain ⟨hl,hr⟩ := both x i (allIdx h n)
  rw [card_length] at hl
  let f : Fin (x i).val → Idx h n := fun k => (i,⟨k.val,by omega⟩)
  have eq : (univ.filter fun a : Idx h n => decide (a.1 = i ∧ a.2.val < (x i).val)) =
      univ.image f := by
    ext ⟨j,k⟩
    simp [f]
    constructor
    · rintro ⟨rfl,hk⟩
      exact ⟨rfl,⟨k.val,hk⟩,rfl⟩
    · rintro ⟨rfl,l,rfl⟩
      exact ⟨rfl,l.isLt⟩
  rw [eq,card_image_of_injective _ (by intro a b e; simp [f] at e; exact Fin.ext e),
    card_univ,Fintype.card_fin] at hl
  exact ⟨hs,hl,by omega⟩

end RunContacts
#print axioms RunContacts.rows
