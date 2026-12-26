import Counting.Complements.MatchExplicit

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

lemma disturb_score (B : Board) (C : Fin B.n → Fin B.n → ℕ) (r c : Fin B.n → ℕ)
    (hr : ∀ x y, C x y ≤ r x) (hc : ∀ x y, C x y ≤ c y) (x y : Fin B.n) :
    (𝔼 σ : Shuffle B.n, if score C σ = score C (force σ x y) then (0:ℝ) else 1) ≤
      (C x y : ℝ) + ((𝔼 z, (r z:ℝ)) + 𝔼 z, (c z:ℝ)) := by
  have he : (𝔼 σ : Shuffle B.n, ((C x y : ℝ) + ((r (σ.symm y) : ℝ) + c (σ x)))) =
      (C x y : ℝ) + ((𝔼 z, (r z : ℝ)) + 𝔼 z, (c z : ℝ)) := by
    rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const,
      inverse_mean y (fun i => (r i : ℝ)), entry_mean x (fun i => (c i : ℝ))]
  rw [← he]
  refine expect_le_expect fun σ _ => ?_
  split_ifs with h
  · positivity
  · have ht := exchange C σ x y
    have h1 := hc x (σ x)
    have h2 := hr (σ.symm y) y
    have h3 := hc (σ.symm y) (σ x)
    have hnat : 1 ≤ C x y + (r (σ.symm y) + c (σ x)) := by omega
    exact_mod_cast hnat

end
end SlotMatch
#print axioms SlotMatch.disturb_score
