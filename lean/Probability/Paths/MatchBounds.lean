import Probability.Paths.MatchPowers

noncomputable section
open Classical Finset
namespace TourFiber.Match
variable {X Y C : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq C]
variable (a : X → C) (b : Y → C) (A S : Finset X) (P : X → Y → Prop)

lemma dense_bound (hP : ∀ x ∈ A, ∀ y z, P x y → P x z → y = z)
    (u : ℕ) (hm : mean A a ≤ u) :
    ((level A P a b (max 1 (2*u))).card : ℝ) ≤ Nat.card (Maps a b) * Real.exp (-(u:ℝ)/12) := by
  rw [Nat.card_eq_fintype_card]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (dense_power a b A P hP u hm)
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _,(le_max_right _ _).trans (mem_filter.mp hp).2⟩

lemma sparse_bound (hP : ∀ x ∈ S, ∀ y z, P x y → P x z → y = z)
    (u : ℕ) (L : ℝ) (hp : 0 < L) (hs : ∀ x ∈ S, L ≤ ((fiber a x \ S).card : ℝ))
    (h1 : A.card ≤ (u-1)^2) (h2 : (A \ S).card ≤ u-1) (h3 : S ⊆ A) :
    ((level A P a b (max 1 (2*u))).card : ℝ) ≤ Nat.card (Maps a b) *
      ((u:ℝ)^2 / L)^4 := by
  rw [Nat.card_eq_fintype_card]
  by_cases h : u ≤ 2
  · have he : level A P a b (max 1 (2*u)) = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro p hm
      have hc := (mem_filter.mp hm).2
      have h4 : (hits A P p).card ≤ A.card := card_le_card (filter_subset _ _)
      exact (not_le_of_gt (show (u-1)^2 < max 1 (2*u) by interval_cases u <;> decide)) (hc.trans (h4.trans h1))
    rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hsub : level A P a b (max 1 (2*u)) ⊆ level S P a b (u+1) := by
    intro p hp
    have h0 : max 1 (2*u) ≤ (hits A P p).card := (mem_filter.mp hp).2
    have h4 : hits A P p ⊆ hits S P p ∪ (A \ S) := by
      intro e he
      obtain ⟨ha,hb⟩ := mem_filter.mp he
      by_cases hh : e ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨hh,hb⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,hh⟩)
    have h5 := h0.trans ((card_le_card h4).trans (card_union_le _ _))
    have hc : u+1 ≤ (hits S P p).card := by omega
    exact mem_filter.mpr ⟨mem_univ _,hc⟩
  have hc : S.card ≤ u^2 := (card_le_card h3).trans (h1.trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
  refine ((Nat.cast_le (α:=ℝ)).mpr (card_le_card hsub)).trans
    ((sparse_power a b S P hP _ hp hs 4 (u+1) (by omega)).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) hp.le) 4) (Nat.cast_nonneg _)

#print axioms sparse_bound
#print axioms dense_bound
end TourFiber.Match
