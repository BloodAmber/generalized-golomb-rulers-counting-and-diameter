import Counting.Exact.ShortInterval
namespace LMTransfer
open Finset Marks Greedy RulerInterval

theorem interval_count (n : ℕ) :
    (sets n lmCap).card = 1 + ∑ a ∈ range n, ∑ m ∈ range n, ∑ D ∈ range n,
      if a+D < n then N m D else 0 := by
  classical
  have he : sets n lmCap = insert ∅ (nonemptySets n) := by
    ext A
    by_cases h : A = ∅
    · subst A
      simp [sets,sorted,differences]
    · simp [nonemptySets,h,Finset.nonempty_iff_ne_empty]
  have h0 : (∅ : Finset ℕ) ∉ nonemptySets n := by simp [nonemptySets]
  have hm : Set.MapsTo index (nonemptySets n) (↑(range n ×ˢ range n ×ˢ range n : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
    intro A ha
    obtain ⟨h1,h2,_⟩ := properties ha
    simp only [mem_coe,mem_product,mem_range,index]
    omega
  rw [he,card_insert_of_not_mem h0,add_comm,card_eq_sum_card_fiberwise hm,
    sum_product]
  simp only [sum_product,fiber]

end LMTransfer
#print axioms LMTransfer.interval_count
