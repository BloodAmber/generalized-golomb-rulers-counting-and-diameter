import Counting.Relative.FineDepth
import Counting.Relative.FineSplit

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}

open LMTransfer

lemma directed_pos (hs : 2 ≤ S) : 1 ≤ directed S := by
  have h : 1 ≤ N 0 0 := by decide
  exact (h.trans (pad_count hs)).trans
    (single_le_sum (f:=fun m => N m S) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : 0+1 < S+1)))

lemma pad_one (hk : 1 ≤ K) (hd : D ≤ K^3) (hs : D+2*K^2+2 ≤ S) (m : ℕ) :
    N m D ≤ directed S := by
  by_cases h : (LMTransfer.layer m D).Nonempty
  · obtain ⟨g,hg⟩ := h
    obtain ⟨⟨hp,hl,hv⟩,he⟩ := mem_layer.mp hg
    have ht := gap_cost hp K
    rw [hl,he] at ht
    have hm : m ≤ 2*K^2 := by
      apply (Nat.cast_le (α:=ℝ)).mp
      push_cast
      apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0 < K by omega) : 0 < (K:ℝ))
      have hd' : (D:ℝ) ≤ (K:ℝ)^3 := by exact_mod_cast hd
      linarith [deficit_cost (le_refl K) (show legalTo K g from fun i _ => hv i)]
    exact (pad_count (by omega : D+m+2 ≤ S)).trans
      (single_le_sum (f:=fun r => N r S) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega : m+1 < S+1)))
  rw [size,not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

lemma pad_interval (hk : 1 ≤ K) (hn : n ≤ K^3) (hs : n+2*K^2+2 ≤ S) :
    intervals n ≤ (n+1)^3*directed S := by
  have ht := directed_pos (by omega : 2 ≤ S)
  rw [intervals,LMTransfer.interval_count]
  apply le_trans (b:=directed S + ∑ _a ∈ range n, ∑ _m ∈ range n, ∑ _D ∈ range n, directed S)
  · refine Nat.add_le_add ht (sum_le_sum fun a _ => sum_le_sum fun m _ =>
      sum_le_sum fun D hD => ?_)
    have hd := mem_range.mp hD
    split
    · exact pad_one hk (by omega : D ≤ K^3) (by omega) m
    exact Nat.zero_le _
  simp only [sum_const,card_range,smul_eq_mul]
  nlinarith [show 0 ≤ n^2*directed S from Nat.zero_le _,show 0 ≤ n*directed S from Nat.zero_le _]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.pad_interval
