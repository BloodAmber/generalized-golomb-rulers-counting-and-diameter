import Counting.Exact.ShortTotal
import Counting.Relative.OptimalRelative

namespace RulerInterval.Relative
open Finset Greedy Marks LMTransfer Filter Topology

def short (H m S : ℕ) := LMTransfer.count H m S (state H [])

def total (H n : ℕ) := 1 + ∑ a ∈ range n, ∑ m ∈ range n, ∑ S ∈ range n,
  if a+S < n then short H m S else 0

def test (H : ℕ) (l : List ℕ) := ∀ d ≤ H, l.count d ≤ lmCap d

lemma short_words (H : ℕ) (g : List ℕ) (m S : ℕ) :
    g ∈ words H m S (state H []) ↔ (∀ x ∈ g, 0 < x) ∧ g.length = m ∧
    test H (segSums g) ∧ g.sum = S := by
  rw [mem_words_to (by simp)]
  simp only [List.append_nil,legalTo,test,reversed_counts]
  tauto

theorem span_transfer (H m S : ℕ) : (bySpan m S H).card = short H m S := by
  have h := fiberFor (P := test H) (L := fun r d => words H r d (state H []))
    (n := S+1) (B := sets (S+1) (capTo (S+1) H)) (fun _ => cut_spec)
    (short_words H) 0 m S
  rw [if_pos (by omega)] at h
  rw [short,count_eq]
  exact h

theorem interval_transfer (H n : ℕ) : (sets n (capTo n H)).card = total H n := by
  simp only [total,short,count_eq]
  exact totalFor (P := test H) (L := fun r d => words H r d (state H []))
    (by simp [test]) (fun _ => cut_spec) (short_words H)

theorem interval_equivalent :
    Tendsto (fun n => (total (cutoff (layer 1 n)) n:ℝ)/(sets n lmCap).card)
      atTop (𝓝 1) := by
  simp only [← interval_transfer]
  exact interval_relative

theorem optimal_equivalent (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K : ℕ => (short (cutoff K) (K*(K+1)/2+t K)
      (greedySum lmCap (K+1) (t K)):ℝ) /
      (2*(Marks.rulers (K*(K+1)/2+t K)).ncard)) atTop (𝓝 1) := by
  simp only [← span_transfer]
  exact optimal_relative t ht

end RulerInterval.Relative
#print axioms RulerInterval.Relative.span_transfer
#print axioms RulerInterval.Relative.interval_transfer
#print axioms RulerInterval.Relative.interval_equivalent
#print axioms RulerInterval.Relative.optimal_equivalent
