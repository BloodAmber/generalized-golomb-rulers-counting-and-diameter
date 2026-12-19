import Counting.Relative.TiltTail

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset LMTransfer

def targets (L d : ℕ) (g : List ℕ) :=
  (Icc 1 L).filter fun x => d ∈ prefixSums (x::g)

def deficit (b i : ℕ) : ℝ := if i ∈ Icc 1 b then (b:ℝ)-i else 0

lemma deficit_nn (b i : ℕ) : 0 ≤ deficit b i := by
  unfold deficit
  split
  · exact sub_nonneg.mpr (Nat.cast_le.mpr (mem_Icc.mp ‹_›).2)
  · exact le_rfl

lemma targets_cost {g : List ℕ} (hp : ∀ y ∈ g, 0 < y) (b L d : ℕ) :
    (b:ℝ)*(targets L d g).card ≤ (min d L:ℕ) + (b:ℝ) + (g.map (deficit b)).sum := by
  induction g generalizing d with
  | nil =>
    have h : targets L d [] ⊆ {d} := by
      intro x hx
      simpa [prefixSums,eq_comm] using (mem_filter.mp hx).2
    have he : ((targets L d []).card:ℝ) ≤ 1 := by exact_mod_cast (card_le_card h).trans (card_singleton _).le
    simp only [List.map_nil,List.sum_nil]
    nlinarith [Nat.cast_nonneg (α:=ℝ) (min d L)]
  | cons y g ih =>
    obtain ⟨hy,hg⟩ := List.forall_mem_cons.mp hp
    specialize ih hg (d-y)
    rw [List.map_cons,List.sum_cons]
    have hs (x) (hx : x ∈ targets L d (y::g)) :
        x = d ∨ x ∈ targets L (d-y) g := by
      obtain ⟨hm,hh⟩ := mem_filter.mp hx
      rw [prefixSums,List.mem_cons,List.mem_map] at hh
      rcases hh with e|⟨r,hr,e⟩
      · exact Or.inl e.symm
      refine Or.inr (mem_filter.mpr ⟨hm,?_⟩)
      rw [prefixSums,List.mem_cons,List.mem_map] at hr ⊢
      rcases hr with h|⟨z,hz,h⟩
      · exact Or.inl (by omega)
      exact Or.inr ⟨z,hz,by omega⟩
    by_cases h : d ≤ L ∧ y ≤ d
    · have hc : targets L d (y::g) ⊆ insert d (targets L (d-y) g) :=
        fun x hx => mem_insert.mpr (hs x hx)
      have hb : ((targets L d (y::g)).card:ℝ) ≤ (targets L (d-y) g).card+1 := by
        exact_mod_cast (card_le_card hc).trans (card_insert_le _ _)
      have he : (b:ℝ) ≤ y + deficit b y := by
        unfold deficit
        split
        · linarith
        · rename_i hh
          rw [mem_Icc] at hh
          rw [add_zero]
          exact_mod_cast (show b ≤ y by omega)
      rw [min_eq_left h.1]
      rw [min_eq_left (show d-y ≤ L by omega),Nat.cast_sub h.2] at ih
      linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) b)]
    by_cases hd : d ≤ L
    · have hc : targets L d (y::g) ⊆ {d} := by
        intro x hx
        rcases hs x hx with e|e
        · exact mem_singleton.mpr e
        obtain ⟨hx,he⟩ := mem_filter.mp e
        rw [prefixSums,List.mem_cons,List.mem_map] at he
        have := (mem_Icc.mp hx).1
        rcases he with he|⟨z,_,he⟩ <;> omega
      have hb : ((targets L d (y::g)).card:ℝ) ≤ 1 := by
        exact_mod_cast (card_le_card hc).trans (card_singleton _).le
      have hn : 0 ≤ (g.map (deficit b)).sum := List.sum_nonneg (by
        intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact deficit_nn _ _)
      nlinarith [deficit_nn b y,Nat.cast_nonneg (α:=ℝ) (min d L)]
    have hc : targets L d (y::g) ⊆ targets L (d-y) g := by
      intro x hx
      exact (hs x hx).resolve_left (by have := (mem_Icc.mp (mem_filter.mp hx).1).2; omega)
    have he' : ((min (d-y) L:ℕ):ℝ) ≤ (min d L:ℕ) := Nat.cast_le.mpr (by omega)
    linarith [deficit_nn b y,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hc))
      (Nat.cast_nonneg (α:=ℝ) b)]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.targets_cost
