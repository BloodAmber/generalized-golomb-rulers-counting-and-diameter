import Counting.Relative.AnyPadding
import Counting.LowerBounds.DeletionRate

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}

open Deletion

def block (A : Finset ℕ) (m L : ℕ) := (range L).filter fun x => m+x ∈ A

lemma block_mem {A : Finset ℕ} {f : ℕ → ℕ} (ha : A ∈ sets n f) (m L : ℕ) :
    block A m L ∈ sets L f := by
  refine valid.mpr ⟨filter_subset _ _,fun d => ?_⟩
  apply le_trans _ ((valid.mp ha).2 d)
  unfold Deletion.hits
  apply card_le_card_of_injOn (fun x => m+x)
  · intro x hx
    obtain ⟨hx,hd,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,hd,by rw [Nat.add_assoc]; exact (mem_filter.mp hx').2⟩
  intro x _ y _ h
  exact Nat.add_left_cancel h

theorem split_count (f : ℕ → ℕ) (m L : ℕ) :
    (sets (m+L) f).card ≤ (sets m f).card*(sets L f).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun A => (block A 0 m,block A m L))
  · intro A h
    exact mem_product.mpr ⟨block_mem h _ _,block_mem h _ _⟩
  intro A ha B hb h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  ext x
  by_cases hm : x < m
  · simpa [block,hm] using (show x ∈ block A 0 m ↔ x ∈ block B 0 m by rw [h1])
  by_cases hn : x < m+L
  · have hl : x-m < L := by omega
    have he : m+(x-m) = x := by omega
    simpa [block,hl,he] using (show x-m ∈ block A m L ↔ x-m ∈ block B m L by rw [h2])
  exact iff_of_false (fun h => hn (mem_range.mp ((valid.mp ha).1 h)))
    (fun h => hn (mem_range.mp ((valid.mp hb).1 h)))

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.split_count
