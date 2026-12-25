import Diameter.Linear.AllLong
import Diameter.Construction.CellGeometry

noncomputable section
open Classical Finset TourFiber Greedy
namespace LMGraph

lemma average_bad {X Y : Type} [Fintype X] [Fintype Y] (B : Finset X)
    (P : X × Y → Prop) (δ ε : ℝ) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (hb : (B.card : ℝ) ≤ δ * Nat.card X)
    (h : ∀ x ∉ B, (Nat.card {y // P (x,y)} : ℝ) / Nat.card Y ≤ ε) :
    (Nat.card {z // P z} : ℝ) / Nat.card (X × Y) ≤ δ + ε := by
  rcases isEmpty_or_nonempty (X × Y) with hi | hn
  · simp [Nat.card_eq_fintype_card, add_nonneg hd he]
  haveI : Nonempty X := ⟨hn.some.1⟩
  haveI : Nonempty Y := ⟨hn.some.2⟩
  let T (x : X) := ({x} : Finset X) ×ˢ (univ.filter fun y => P (x,y))
  have hsub : univ.filter P ⊆ (B ×ˢ univ) ∪ (univ \ B).biUnion T := by
    rintro ⟨x,y⟩ hxy
    by_cases hx : x ∈ B
    · exact mem_union_left _ (mem_product.mpr ⟨hx,mem_univ _⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨mem_univ _,hx⟩,
      mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hxy).2⟩⟩⟩)
  have hc : Nat.card {z // P z} ≤ B.card * Nat.card Y + ∑ x ∈ univ \ B, (T x).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card,
      ← card_univ, ← card_product]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hy : (0 : ℝ) < Nat.card Y := by exact_mod_cast Nat.card_pos
  rw [div_le_iff₀ (by exact_mod_cast (Nat.card_pos (α := X × Y)) : (0 : ℝ) < Nat.card (X × Y))]
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.card_prod, Nat.cast_mul, add_mul]
  refine add_le_add (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb hy.le) ?_
  calc
    _ ≤ ∑ _x ∈ univ \ B, ε * Nat.card Y := by
      apply sum_le_sum
      intro x hx
      simpa [T, Nat.card_eq_fintype_card, Fintype.card_subtype] using
        (div_le_iff₀ hy).mp (h x (mem_sdiff.mp hx).2)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show (univ \ B).card ≤ Nat.card X by
          rw [Nat.card_eq_fintype_card]; exact card_le_univ _)) hy.le) he

#print axioms average_bad

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U : ℕ)
local notation "G" => graph hK t b U
variable (m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t b U) m

include ht in
theorem averaged_long (hm : m = K*(K+1)/2+t) (M D : ℕ) (hD : K+1 < D) :
    (Nat.card {s : (N).Experiment // ∃ d ≥ D, ∃ x, (N).Reads x s ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) /
      Nat.card (N).Experiment ≤
    (Fintype.card (Vertex K t) : ℝ)^2 / (M+1).factorial +
    2 * Real.exp (-(D : ℝ) + (1 + (Real.exp 1 - 1) *
      (((2 * M : ℕ) : ℝ) * (Fintype.card (Vertex K t) * (1 + Real.log K))))) := by
  let B := univ.filter fun p => ∃ i j, M+1 ≤ (G).mult i j p
  refine average_bad B _ _ _ (by positivity) (by positivity) ?_ ?_
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), Nat.card_eq_fintype_card]
    exact_mod_cast (G).max_tail (M+1)
  intro p hp
  refine all_long_tail hK ht b U m hm p ?_ hD
  intro v x
  by_cases hx : ∃ j : Vertex K t, weight j = x
  · obtain ⟨j,rfl⟩ := hx
    have hj : (G).mult v j p ≤ M := by
      by_contra! hh
      exact hp (mem_filter.mpr ⟨mem_univ _,v,j,hh⟩)
    refine le_trans (card_le_card ?_) hj
    intro e he
    obtain ⟨hs,hw⟩ := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _,hs,Fin.ext ?_⟩
    change weight (p.val e).val.2 = weight j at hw
    unfold weight num at hw
    omega
  · have he : (univ.filter fun e : (G).Arc =>
        e.val.1 = v ∧ weight (p.val e).val.2 = x) = ∅ := by
      ext e
      simp [show weight (p.val e).val.2 ≠ x from fun h => hx ⟨_,h⟩]
    exact le_trans (le_of_eq (congrArg Finset.card he)) (by simp)

#print axioms averaged_long
end LMGraph
