import Counting.Relative.Transfer

namespace RulerInterval.Relative
open Greedy Saturation Finset

def hits (K d : ℕ) (g : List ℕ) :=
  (Icc 2 (K+2)).filter fun x => d ∈ prefixSums (x::g)

lemma offset_ge {y z r : ℕ} {g : List ℕ}
    (hr : r ∈ prefixSums (y::z::g)) : r = y ∨ y+z ≤ r := by
  simp only [prefixSums,List.mem_cons,List.mem_map] at hr
  rcases hr with h|⟨v,hv,h⟩
  · exact Or.inl h
  rcases hv with rfl|⟨w,_,rfl⟩ <;> omega

theorem two_choices {K : ℕ} {g : List ℕ} (ha : AdjSumGe (K+2) g) (d : ℕ) :
    (hits K d g).card ≤ 2 := by
  induction g generalizing d with
  | nil =>
    have hs : hits K d [] ⊆ {d} := by
      intro x hx
      simpa [prefixSums,eq_comm] using (mem_filter.mp hx).2
    exact (card_le_card hs).trans (by simp)
  | cons y g ih =>
    by_cases hd : d ≤ K+2
    · have hs : hits K d (y::g) ⊆ {d,d-y} := by
        intro x hx
        obtain ⟨hx,hh⟩ := mem_filter.mp hx
        have hx' := mem_Icc.mp hx
        rw [prefixSums,List.mem_cons,List.mem_map] at hh
        rw [mem_insert,mem_singleton]
        rcases hh with he|⟨r,hr,he⟩
        · exact Or.inl he.symm
        cases g with
        | nil => simp [prefixSums] at hr; omega
        | cons z l =>
          rw [AdjSumGe] at ha
          have := offset_ge hr
          omega
      exact (card_le_card hs).trans (by simpa using card_insert_le d ({d-y} : Finset ℕ))
    have ht : AdjSumGe (K+2) g := by
      cases g with
      | nil => trivial
      | cons z l => exact ha.2
    apply le_trans _ (ih ht (d-y))
    apply card_le_card
    intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    have hx' := mem_Icc.mp hx
    rw [prefixSums,List.mem_cons,List.mem_map] at hh
    refine mem_filter.mpr ⟨hx,?_⟩
    rw [prefixSums,List.mem_cons,List.mem_map]
    rcases hh with he|⟨r,hr,he⟩
    · omega
    rw [prefixSums,List.mem_cons,List.mem_map] at hr
    rcases hr with h|⟨z,hz,h⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨z,hz,by omega⟩

end RulerInterval.Relative
#print axioms RulerInterval.Relative.two_choices
