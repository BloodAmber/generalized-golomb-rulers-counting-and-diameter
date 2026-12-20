import Counting.LowerBounds.DeletionLong

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}
variable {r M δ : ℝ} {S : Finset ℕ}

private def expand (F : Finset (Finset ℕ)) (n : ℕ) : ℕ → Finset (Finset ℕ)
  | 0 => F
  | m+1 => let G := expand F n m
           G ∪ (range n ×ˢ G).image (fun p => insert p.1 p.2)

private lemma size (F : Finset (Finset ℕ)) (n m : ℕ) :
    (expand F n m).card ≤ F.card*(n+1)^m := by
  induction m with
  | zero => simp [expand]
  | succ m ih =>
    rw [expand]
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add_left card_image_le _).trans
    rw [card_product,card_range,pow_succ,← mul_assoc]
    nlinarith [Nat.mul_le_mul_left n ih]

private lemma recover {F : Finset (Finset ℕ)} {m : ℕ}
    (ha : A ⊆ range n) (hb : B ∈ F) (hs : B ⊆ A) (hc : A.card ≤ B.card + m) :
    A ∈ expand F n m := by
  induction m generalizing A with
  | zero =>
    have := eq_of_subset_of_card_le hs (by omega)
    exact this ▸ hb
  | succ m ih =>
    rw [expand,mem_union]
    by_cases h : A ⊆ B
    · exact Or.inl (ih ha hs (by have := card_le_card h; omega))
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h
    have hh : B ⊆ A.erase x := subset_erase.mpr ⟨hs,hx'⟩
    have hu := ih ((erase_subset x A).trans ha) hh (by rw [card_erase_of_mem hx]; omega)
    exact Or.inr (mem_image.mpr ⟨(x,A.erase x),mem_product.mpr ⟨ha hx,hu⟩,insert_erase hx⟩)

lemma compare_families {U V : Finset (Finset ℕ)} {m : ℕ}
    (hu : ∀ A ∈ U, A ⊆ range n)
    (h : ∀ A ∈ U, ∃ B ∈ V, B ⊆ A ∧ A.card ≤ B.card + m) :
    U.card ≤ V.card*(n+1)^m := by
  refine le_trans (card_le_card ?_) (size _ _ _)
  intro A ha
  obtain ⟨B,hb,hs,hc⟩ := h A ha
  exact recover (hu A ha) hb hs hc

lemma compare {m : ℕ}
    (h : ∀ A ∈ sets n f, ∃ B ∈ sets n g, B ⊆ A ∧ A.card ≤ B.card + m) :
    (sets n f).card ≤ (sets n g).card*(n+1)^m := by
  classical
  exact compare_families (fun _ ha => mem_powerset.mp (mem_filter.mp ha).1) h

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.compare
