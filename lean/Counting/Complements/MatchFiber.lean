import Counting.Complements.MatchLocal

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

private lemma expect_cast {k m : ℕ} (h : m = k) (g : Shuffle m → ℝ) :
    (𝔼 σ : Shuffle k, g (h.symm ▸ σ)) = 𝔼 σ : Shuffle m, g σ := by
  subst h
  rfl

theorem fiber_average {Ω : Type} [Fintype Ω] (n : Ω → ℕ) (F : Ω → ℝ)
    (G : (w : Ω) → Shuffle (n w) → ℝ)
    (h : ∀ k : ℕ, ∀ σ : Shuffle k, ∃ e : Ω ≃ Ω,
      ∀ w (hw : n w = k), F (e w) = G w (hw.symm ▸ σ) ∧ n (e w) = k) :
    (𝔼 w, F w) = 𝔼 w, 𝔼 σ, G w σ := by
  classical
  have hsum : (∑ w : Ω, F w) = ∑ w : Ω, 𝔼 σ, G w σ := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image n) (g := n)
      (fun w _ => Finset.mem_image_of_mem n (Finset.mem_univ w)) F]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image n) (g := n)
      (fun w _ => Finset.mem_image_of_mem n (Finset.mem_univ w)) (fun w => 𝔼 σ, G w σ)]
    refine Finset.sum_congr rfl fun k _ => ?_
    set S : Finset Ω := Finset.univ.filter (fun w => n w = k)
    have hfixed : ∀ σ : Shuffle k,
        (∑ w ∈ S, F w) = ∑ w ∈ S.attach, G w.1 ((Finset.mem_filter.mp w.2).2.symm ▸ σ) := by
      intro σ
      obtain ⟨e, he⟩ := h k σ
      have himg : S.image e = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he w (Finset.mem_filter.mp hw).2).2⟩
        · rw [Finset.card_image_of_injective S e.injective]
      calc
        ∑ w ∈ S, F w = ∑ w ∈ S.image e, F w := by rw [himg]
        _ = ∑ w ∈ S, F (e w) := Finset.sum_image (fun a _ b _ hab => e.injective hab)
        _ = ∑ w ∈ S.attach, F (e w.1) := (Finset.sum_attach S (fun w => F (e w))).symm
        _ = ∑ w ∈ S.attach, G w.1 ((Finset.mem_filter.mp w.2).2.symm ▸ σ) :=
          Finset.sum_congr rfl fun w _ => (he w.1 (Finset.mem_filter.mp w.2).2).1
    haveI : Nonempty (Shuffle k) := ⟨Equiv.refl (Fin k)⟩
    calc
      ∑ w ∈ S, F w = 𝔼 σ : Shuffle k, ∑ w ∈ S, F w := (Fintype.expect_const _).symm
      _ = 𝔼 σ : Shuffle k, ∑ w ∈ S.attach, G w.1 ((Finset.mem_filter.mp w.2).2.symm ▸ σ) :=
        Finset.expect_congr rfl fun σ _ => hfixed σ
      _ = ∑ w ∈ S.attach, 𝔼 σ : Shuffle k, G w.1 ((Finset.mem_filter.mp w.2).2.symm ▸ σ) :=
        Finset.expect_sum_comm _ _ _
      _ = ∑ w ∈ S.attach, 𝔼 σ : Shuffle (n w.1), G w.1 σ :=
        Finset.sum_congr rfl fun w _ => expect_cast (Finset.mem_filter.mp w.2).2 (G w.1)
      _ = ∑ w ∈ S, 𝔼 σ : Shuffle (n w), G w σ :=
        Finset.sum_attach S (fun w => 𝔼 σ : Shuffle (n w), G w σ)
  simp only [Finset.expect_eq_sum_div_card, hsum]

end
end SlotMatch
#print axioms SlotMatch.fiber_average
