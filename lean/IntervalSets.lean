import Mathlib.Tactic
import PointSets

namespace RulerInterval
open Marks Greedy Finset
noncomputable section

def sets (n : ℕ) (f : ℕ → ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.range n).powerset.filter (fun A => ∀ d, (differences (sorted A)).count d ≤ f d)

private lemma exists_start_gap {A : Finset ℕ} (hA : A.Nonempty) :
    ∃ p : ℕ × List ℕ, (∀ x ∈ p.2, 1 ≤ x) ∧ points p.1 p.2 = sorted A := by
  have hs : (sorted A).Pairwise (· < ·) := Finset.sort_sorted_lt A
  cases he : sorted A with
  | nil =>
    have hcard : A.card = 0 := by
      rw [← Finset.length_sort (s := A) (r := (· ≤ ·)), ← sorted, he]
      rfl
    exact absurd (Finset.card_eq_zero.mp hcard) hA.ne_empty
  | cons a l =>
    rw [he] at hs
    obtain ⟨g, hg, hpt⟩ := recover a l hs
    exact ⟨(a, g), fun x hx => hg x hx, hpt⟩

private def code (A : Finset ℕ) : ℕ × List ℕ :=
  if h : A.Nonempty then Classical.choose (exists_start_gap h) else (0, [])

private lemma code_spec {A : Finset ℕ} (hA : A.Nonempty) :
    (∀ x ∈ (code A).2, 1 ≤ x) ∧ points (code A).1 (code A).2 = sorted A := by
  simpa [code, hA] using Classical.choose_spec (exists_start_gap hA)

theorem encode_sets (n : ℕ) (f : ℕ → ℕ) :
    ∃ S : Finset (List ℕ),
      (sets n f).card ≤ 1 + n * S.card ∧
      ∀ g ∈ S, (∀ x ∈ g, 1 ≤ x) ∧ g.sum ≤ n ∧ g.length ≤ n ∧ ∀ d, (segSums g).count d ≤ f d := by
  classical
  let N : Finset (Finset ℕ) := (sets n f).filter Finset.Nonempty
  let S : Finset (List ℕ) := N.image (fun A => (code A).2)
  refine ⟨S, ?_, ?_⟩
  · have hsub :
        sets n f ⊆
          ({∅} : Finset (Finset ℕ)) ∪
            (Finset.range n ×ˢ S).image (fun p => (points p.1 p.2).toFinset) := by
      intro A hA
      rcases A.eq_empty_or_nonempty with rfl | hne
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self ∅)
      · apply Finset.mem_union_right
        have hspec := code_spec hne
        have hmem_range : A ⊆ Finset.range n := by
          have hA' : A ⊆ Finset.range n ∧ ∀ d, (differences (sorted A)).count d ≤ f d := by
            simpa [sets] using hA
          exact hA'.1
        have ha_mem_sorted : (code A).1 ∈ sorted A := by
          rw [← hspec.2]
          simp [points]
        have ha_mem_A : (code A).1 ∈ A := (Finset.mem_sort (r := (· ≤ ·))).mp ha_mem_sorted
        have ha_range : (code A).1 ∈ Finset.range n := hmem_range ha_mem_A
        have hg_S : (code A).2 ∈ S :=
          Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hne⟩, rfl⟩
        refine Finset.mem_image.mpr ⟨((code A).1, (code A).2), Finset.mem_product.mpr ⟨ha_range, hg_S⟩, ?_⟩
        rw [hspec.2, sorted, Finset.sort_toFinset]
    calc
      (sets n f).card
        ≤ (({∅} : Finset (Finset ℕ)) ∪
            (Finset.range n ×ˢ S).image (fun p => (points p.1 p.2).toFinset)).card :=
          Finset.card_le_card hsub
      _ ≤ ({∅} : Finset (Finset ℕ)).card +
            ((Finset.range n ×ˢ S).image (fun p => (points p.1 p.2).toFinset)).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + (Finset.range n ×ˢ S).card := by
          rw [Finset.card_singleton]
          exact Nat.add_le_add_left Finset.card_image_le 1
      _ = 1 + n * S.card := by
          simp [Finset.card_product, Finset.card_range]
  · intro g hg
    rcases Finset.mem_image.mp hg with ⟨A, hAN, rfl⟩
    obtain ⟨hA, hne⟩ := Finset.mem_filter.mp hAN
    have hspec := code_spec hne
    have hA' : A ⊆ Finset.range n ∧ ∀ d, (differences (sorted A)).count d ≤ f d := by
      simpa [sets] using hA
    have hlast_mem : (code A).1 + (code A).2.sum ∈ sorted A := by
      rw [← hspec.2]
      exact List.mem_of_getLast? (last_point (code A).1 (code A).2)
    have hlast_lt : (code A).1 + (code A).2.sum < n :=
      Finset.mem_range.mp (hA'.1 ((Finset.mem_sort (r := (· ≤ ·))).mp hlast_mem))
    have hlen_le : (code A).2.length + 1 ≤ n := by
      have h1 : (code A).2.length + 1 = A.card := by
        rw [← length_points (code A).1 (code A).2, hspec.2, sorted, Finset.length_sort]
      have h2 : A.card ≤ n := by
        simpa [Finset.card_range] using Finset.card_le_card hA'.1
      omega
    refine ⟨hspec.1, by omega, by omega, fun d => ?_⟩
    rw [← distances (code A).1 (code A).2, hspec.2]
    exact hA'.2 d

#print axioms encode_sets

end
end RulerInterval
