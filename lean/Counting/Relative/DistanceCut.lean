import Counting.Relative.DistanceTail
import Counting.LowerBounds.GapCeiling
import Counting.Interval.IntervalCount

noncomputable section
namespace RulerInterval.Relative
open Finset Real RulerGrid Greedy Classical

def capTo (n D d : ℕ) := if d ≤ D then lmCap d else n

def maxMarks (K : ℕ) : ℝ := (K:ℝ)^2/2 + 4*K

lemma cut_spec {n D : ℕ} {A : Finset ℕ} :
    A ∈ sets n (capTo n D) ↔ A ⊆ range n ∧ ∀ d ≤ D, pairs A d ≤ lmCap d := by
  rw [sets,mem_filter,mem_powerset]
  refine ⟨fun h => ⟨h.1,fun d hd => ?_⟩,fun h => ⟨h.1,fun d => ?_⟩⟩
  · simpa [pairs,capTo,hd] using h.2 d
  · change pairs A d ≤ capTo n D d
    unfold capTo
    split
    · exact h.2 d ‹_›
    · exact (pairs_card A d).trans (by simpa using card_le_card h.1)

lemma cut_size {n D : ℕ} {A : Finset ℕ} (hk : 1 ≤ layer 1 n) (hd : layer 1 n ≤ D)
    (ha : A ∈ sets n (capTo n D)) : (A.card:ℝ) ≤ maxMarks (layer 1 n) := by
  have h1 : 1 ≤ (layer 1 n:ℝ) := by exact_mod_cast hk
  have hf : ∀ i ∈ Icc 1 (layer 1 n), (capTo n D i:ℝ) ≤ 1*i+0 := by
    intro i hi
    rw [capTo,if_pos ((mem_Icc.mp hi).2.trans hd),one_mul,add_zero]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  have h := gap_ceiling one_pos le_rfl h1 (layer_bracket one_pos n).2 hf ha
  have hg : (A.card:ℝ) ≤ gaps A + (1:ℝ) := by
    exact_mod_cast (show A.card ≤ gaps A + 1 by unfold gaps; omega)
  unfold maxMarks
  linarith

theorem cut_sandwich {n D : ℕ} (hk : 1 ≤ layer 1 n) (hd : layer 1 n ≤ D) :
    sets n lmCap ⊆ sets n (capTo n D) ∧
    sets n (capTo n D) ⊆ sets n lmCap ∪ rejected n D (maxMarks (layer 1 n)) := by
  constructor
  · intro A ha
    rw [sets,mem_filter,mem_powerset] at ha
    exact cut_spec.mpr ⟨ha.1,fun d _ => ha.2 d⟩
  intro A ha
  obtain ⟨hs,hf⟩ := cut_spec.mp ha
  by_cases h : ∀ d, pairs A d ≤ lmCap d
  · exact mem_union_left _ (by rw [sets,mem_filter,mem_powerset]; exact ⟨hs,h⟩)
  push_neg at h
  obtain ⟨d,h⟩ := h
  have hl : D < d := lt_of_not_ge fun he => not_lt_of_ge (hf d he) h
  unfold lmCap at h
  have hx : A.card ≤ n := by simpa using card_le_card hs
  have hu : d ≤ n := by have := pairs_card A d; omega
  exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨hl,hu⟩,
    mem_filter.mpr ⟨mem_powerset.mpr hs,cut_size hk hd ha,by omega⟩⟩)

end RulerInterval.Relative
#print axioms RulerInterval.Relative.cut_sandwich
