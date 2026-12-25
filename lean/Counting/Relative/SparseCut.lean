import Counting.Relative.FineTrim

namespace RulerInterval.Relative.Fine
open Greedy Finset Deletion Marks Layers

def liftCut (t a y : ℕ) := if y < t then y else y+a

lemma compress_cut {A : Finset ℕ} {n H a t m : ℕ}
    (ha : A ∈ sets n lmCap) (hh : H < a) (ht : t+2*a ≤ n)
    (hs : (A.filter fun x => t ≤ x ∧ x < t+2*a).card ≤ m) :
    ∃ B ∈ sets (n-a) (capTo (n-a) H),
      B.image (liftCut t a) ⊆ A ∧ A.card ≤ (B.image (liftCut t a)).card + m := by
  let B := (range (n-a)).filter fun y => (y < t ∨ t+a ≤ y) ∧ liftCut t a y ∈ A
  obtain ⟨hn,hg⟩ := Deletion.valid.mp ha
  refine ⟨B,Deletion.valid.mpr ⟨filter_subset _ _,?_⟩,⟨?_,?_⟩⟩
  · intro d
    unfold capTo
    split
    · apply le_trans _ (hg d)
      apply card_le_card_of_injOn (liftCut t a)
      · intro y hy
        obtain ⟨hb,hd,hb'⟩ := mem_filter.mp hy
        obtain ⟨_,h1,h2⟩ := mem_filter.mp hb
        obtain ⟨_,h3,h4⟩ := mem_filter.mp hb'
        have he : liftCut t a y + d = liftCut t a (y+d) := by
          unfold liftCut
          split_ifs <;> omega
        exact mem_filter.mpr ⟨h2,hd,he.symm ▸ h4⟩
      · intro x _ y _ he
        unfold liftCut at he
        split_ifs at he <;> omega
    · exact (card_le_card ((filter_subset _ B).trans (filter_subset _ _))).trans
        (card_range _).le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2.2
  · have hu : A ⊆ B.image (liftCut t a) ∪ (A.filter fun x => t ≤ x ∧ x < t+2*a) := by
      intro x hx
      have h := mem_range.mp (hn hx)
      rw [mem_union]
      by_cases hx1 : x < t
      · have he : liftCut t a x = x := if_pos hx1
        exact Or.inl (mem_image.mpr ⟨x,mem_filter.mpr
          ⟨mem_range.mpr (by omega),Or.inl hx1,by rw [he]; exact hx⟩,he⟩)
      by_cases hx2 : x < t+2*a
      · exact Or.inr (mem_filter.mpr ⟨hx,by omega,hx2⟩)
      have he : liftCut t a (x-a) = x := by unfold liftCut; split <;> omega
      exact Or.inl (mem_image.mpr ⟨x-a,mem_filter.mpr
        ⟨mem_range.mpr (by omega),Or.inr (by omega),by rw [he]; exact hx⟩,he⟩)
    exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left hs _))

end RulerInterval.Relative.Fine
