import Counting.Interval.IntervalSets
import Counting.Optimal.CountLayer

namespace RulerInterval
open Greedy ExactRuler LMScale RulerEntropy Marks
noncomputable section

private lemma mem_points_le (a : ℕ) (g : List ℕ) :
    ∀ x ∈ points a g, x ≤ a + g.sum := by
  induction g generalizing a with
  | nil => simp [points, prefixSums]
  | cons y g ih =>
    intro x hx
    rw [Marks.step, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · have h := ih (a + y) x hx
      simp [List.sum_cons] at h ⊢
      omega

theorem embed_classes {K n : ℕ} (hd : greedySum lmCap (K+1) 0 < n) :
    (classes K 0).card ≤ (sets n lmCap).card := by
  classical
  let G : Finset (List ℕ) := (good lmCap (K+1) 0).toFinset
  have h1 : (classes K 0).card ≤ G.card := by
    simpa [classes, G] using (Finset.card_image_le (s := G) (f := unoriented))
  have hinj : Set.InjOn marks (G : Set (List ℕ)) := by
    intro g₁ hg₁ g₂ hg₂ he
    have h1' := (mem_good lmCap (K+1) 0 g₁).mp (List.mem_toFinset.mp hg₁)
    have h2' := (mem_good lmCap (K+1) 0 g₂).mp (List.mem_toFinset.mp hg₂)
    exact marks_injective h1'.1.1 h2'.1.1 he
  have hsub : G.image marks ⊆ sets n lmCap := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨g, hg, rfl⟩
    obtain ⟨hv, hsum⟩ := (mem_good lmCap (K+1) 0 g).mp (List.mem_toFinset.mp hg)
    rw [sets, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      have hle : x ≤ 0 + g.sum := mem_points_le 0 g x (List.mem_toFinset.mp hx)
      exact Finset.mem_range.mpr (by omega)
    · intro d
      rw [sorted_marks hv.1, distances]
      exact hv.2.2 d
  calc
    (classes K 0).card ≤ G.card := h1
    _ = (G.image marks).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (sets n lmCap).card := Finset.card_le_card hsub

#print axioms embed_classes

end
end RulerInterval
