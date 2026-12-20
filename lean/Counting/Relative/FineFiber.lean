import Counting.Relative.FineCompare
import Counting.Interval.MarkTiltCount

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}
open Layers Marks
open scoped Classical

lemma code_size {A : Finset ℕ} (h : A.Nonempty) :
    (code A).2.length + 1 = A.card := by
  rw [← length_points (code A).1 (code A).2,(code_spec h).2,sorted,length_sort]

def groupAt (n m a D : ℕ) :=
  (LMTransfer.nonemptySets n).filter (fun A => LMTransfer.index A = (a,m,D))

lemma fixed_upper (hs : S < n) (m : ℕ) :
    LMTransfer.N m S ≤ (Layers.slice n m).card := by
  have he := LMTransfer.fiber n 0 m S
  rw [if_pos (by simpa using hs)] at he
  rw [← he]
  apply card_le_card
  intro A h
  obtain ⟨ha,hi⟩ := mem_filter.mp h
  obtain ⟨ha,hne⟩ := mem_filter.mp ha
  rw [LMTransfer.index,Prod.mk.injEq,Prod.mk.injEq] at hi
  exact mem_filter.mpr ⟨ha,by rw [← code_size hne,hi.2.1]⟩

lemma fixed_pad (hs : n+m+2 ≤ S) :
    (Layers.slice n m).card ≤ n^2*LMTransfer.N (m+1) S := by
  let F := fun p : ℕ × ℕ => groupAt n m p.1 p.2
  let I := range n ×ˢ range n
  have sub : Layers.slice n m ⊆ I.biUnion F := by
    intro A h
    obtain ⟨ha,hc⟩ := mem_filter.mp h
    have he : A.Nonempty := card_pos.mp (by omega)
    have hx : A ∈ LMTransfer.nonemptySets n := mem_filter.mpr ⟨ha,he⟩
    have ht := (LMTransfer.propertiesFor (P:=fun l => ∀ d, l.count d ≤ lmCap d)
      (LMTransfer.full_spec n) LMTransfer.full_words hx).1
    have hm : (code A).2.length = m := by have := code_size he; omega
    refine mem_biUnion.mpr ⟨((code A).1,(code A).2.sum),?_,mem_filter.mpr ⟨hx,?_⟩⟩
    · simp only [I,mem_product,mem_range]
      omega
    simp [LMTransfer.index,hm]
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  apply le_trans (b:=∑ _p ∈ I, LMTransfer.N (m+1) S)
  · refine sum_le_sum fun p hp => ?_
    have hd := mem_range.mp (mem_product.mp hp).2
    unfold F groupAt
    rw [LMTransfer.fiber]
    split
    · exact pad_count (by omega)
    exact Nat.zero_le _
  simp [I,sq]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.fixed_upper
#print axioms RulerInterval.Relative.Fine.fixed_pad
