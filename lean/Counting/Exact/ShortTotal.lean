import Counting.Exact.ShortInterval
namespace LMTransfer
open Finset Marks Greedy RulerInterval

open scoped Classical
variable {n : ℕ} {B : Finset (Finset ℕ)} {P : List ℕ → Prop}
  {L : ℕ → ℕ → Finset (List ℕ)}

theorem totalFor (hempty : P []) (hB' : ∀ A, A ∈ B ↔ A ⊆ range n ∧ P (differences (sorted A)))
    (hL' : ∀ g m D, g ∈ L m D ↔ (∀ x ∈ g, 0 < x) ∧ g.length = m ∧
      P (segSums g) ∧ g.sum = D) :
    B.card = 1 + ∑ a ∈ range n, ∑ m ∈ range n, ∑ D ∈ range n,
      if a+D < n then (L m D).card else 0 := by
  classical
  have he : B = insert ∅ (B.filter Finset.Nonempty) := by
    ext A
    by_cases h : A = ∅
    · subst A
      simp [hB',sorted,differences,hempty]
    · simp [h,Finset.nonempty_iff_ne_empty]
  have h0 : (∅ : Finset ℕ) ∉ B.filter Finset.Nonempty := by simp
  have hm : Set.MapsTo index (B.filter Finset.Nonempty) (↑(range n ×ˢ range n ×ˢ range n : Finset (ℕ × ℕ × ℕ)) : Set (ℕ × ℕ × ℕ)) := by
    intro A ha
    obtain ⟨h1,h2,_⟩ := propertiesFor hB' hL' ha
    simp only [mem_coe,mem_product,mem_range,index]
    omega
  rw [he,card_insert_of_not_mem h0,add_comm,card_eq_sum_card_fiberwise hm,
    sum_product]
  simp only [sum_product,fiberFor hB' hL']

theorem interval_count (n : ℕ) :
    (sets n lmCap).card = 1 + ∑ a ∈ range n, ∑ m ∈ range n, ∑ D ∈ range n,
      if a+D < n then N m D else 0 := by
  simp only [size]
  exact totalFor (P := fun l => ∀ d, l.count d ≤ lmCap d)
    (by simp) (full_spec n) full_words

end LMTransfer
#print axioms LMTransfer.interval_count
