import Counting.LowerBounds.LayerSuffix

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}

def candidates (I : Finset ℕ) (k a y : ℕ) (g : List ℕ) :=
  I.filter (fun x => k < y+x ∧ a ∈ suffixSumsPlus x (g++[y]))

lemma two (hg : AdjOk (k+1) (g++[y])) (J : Finset ℕ)
    (hJ : J ⊆ candidates I k a y g) (u : ℕ) (hu : ∀ x ∈ J, u ≤ x ∧ x < u+(k+1)) :
    J.card ≤ 2 := by
  obtain ⟨i,j,h⟩ := two_endings (d:=a) (low:=u) hg
  have hs : J ⊆ {i,j} := by
    intro x hx
    simp only [mem_insert,mem_singleton]
    exact h x (hu x hx).1 (hu x hx).2 (mem_filter.mp (hJ hx)).2.2
  exact (card_le_card hs).trans (by exact (card_insert_le i {j}).trans (by simp))

lemma two_low (hg : AdjOk (k+1) (g++[y])) (hI : ∀ x ∈ I, x ≤ k+s)
    (hy : y+s ≤ k) : (candidates I k a y g).card ≤ 2 := by
  apply two hg _ (Subset.refl _) s
  intro x hx
  obtain ⟨hi,hx',_⟩ := mem_filter.mp hx
  have := hI x hi
  omega

lemma four (hg : AdjOk (k+1) (g++[y])) (hI : ∀ x ∈ I, x ≤ k+s)
    (hs : s ≤ k) : (candidates I k a y g).card ≤ 4 := by
  let J := candidates I k a y g
  have h1 := two hg _ (show J.filter (fun x => x ≤ k) ⊆ candidates I k a y g from
    filter_subset _ _) 0 (by intro x hx; have := (mem_filter.mp hx).2; omega)
  have h2 := two hg _ (show J.filter (fun x => ¬x ≤ k) ⊆ candidates I k a y g from
    filter_subset _ _) k (by
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
      have := hI x (mem_filter.mp hx1).1
      omega)
  rw [← filter_card_add_filter_neg_card_eq_card (fun x => x ≤ k)]
  exact Nat.add_le_add h1 h2

lemma one_low (hg : AdjOk (k+1) g) (hI : ∀ x ∈ I, x ≤ k+s)
    (hy : y+s ≤ k) (hl : 2*k+2 ≤ a) (hu : a ≤ 2*k+6*s) (hn : ¬ near k s g) :
    (candidates I k a y g).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hi
  obtain ⟨h4,h5,h6⟩ := mem_filter.mp hj
  exact (unique_hit hg hn hl hu (hI i h1) hy h2 h3).trans
    (unique_hit hg hn hl hu (hI j h4) hy h5 h6).symm

end RulerInterval.Layers
#print axioms RulerInterval.Layers.four
#print axioms RulerInterval.Layers.one_low
