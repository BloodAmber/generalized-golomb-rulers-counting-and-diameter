import Counting.Complements.RunJoin

namespace Pieces
open Finset

theorem sum_fibres {W D : Type} [Fintype D] {X Y : D → Type} [∀ d, Fintype (X d)]
    [∀ d, Fintype (Y d)] (L : List W) (hn : L.Nodup)
    (P : ∀ d, X d → Y d → W → Prop) (f : W → ℝ) (g : ∀ d, X d → Y d → ℝ)
    (hc : ∀ w ∈ L, ∃! t : Σ d, X d × Y d, P t.1 t.2.1 t.2.2 w)
    (hs : ∀ d x y w, P d x y w → w ∈ L ∧ f w = g d x y) :
    (L.map f).sum = ∑ d, ∑ x, ∑ y, (Nat.card {w // P d x y w} : ℝ) * g d x y := by
  classical
  let F : (Σ d, X d × Y d) → Finset W := fun t => L.toFinset.filter (fun w => P t.1 t.2.1 t.2.2 w)
  have hU : L.toFinset = (univ : Finset (Σ d, X d × Y d)).biUnion F := by
    ext w
    simp only [F, mem_biUnion, mem_univ, true_and, mem_filter, List.mem_toFinset]
    constructor
    · intro hw
      obtain ⟨t, ht, _⟩ := hc w hw
      exact ⟨t, hw, ht⟩
    · rintro ⟨_, hw, _⟩
      exact hw
  have hD : Set.PairwiseDisjoint (univ : Finset (Σ d, X d × Y d)) F := by
    intro t₁ _ t₂ _ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ => ?_
    have hwL : w ∈ L := List.mem_toFinset.mp (mem_filter.mp hw₁).1
    have h₁ : P t₁.1 t₁.2.1 t₁.2.2 w := (mem_filter.mp hw₁).2
    have h₂ : P t₂.1 t₂.2.1 t₂.2.2 w := (mem_filter.mp hw₂).2
    obtain ⟨_, _, huniq⟩ := hc w hwL
    exact hne ((huniq t₁ h₁).trans (huniq t₂ h₂).symm)
  rw [← List.sum_toFinset f hn, hU, Finset.sum_biUnion hD, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hfg : ∑ w ∈ F ⟨d, (x, y)⟩, f w = ∑ _w ∈ F ⟨d, (x, y)⟩, g d x y :=
    Finset.sum_congr rfl fun w hw => (hs d x y w (mem_filter.mp hw).2).2
  rw [hfg, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have e : ↥(F ⟨d, (x, y)⟩) ≃ {w // P d x y w} :=
    { toFun := fun w => ⟨w.1, (mem_filter.mp w.2).2⟩
      invFun := fun w => ⟨w.1, mem_filter.mpr ⟨List.mem_toFinset.mpr (hs d x y w.1 w.2).1, w.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : (F ⟨d, (x, y)⟩).card = Nat.card {w // P d x y w} := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard]

end Pieces
#print axioms Pieces.sum_fibres
