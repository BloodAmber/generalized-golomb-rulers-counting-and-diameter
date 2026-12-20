import Counting.Relative.AnyPadding

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter
open scoped Topology
variable {K n H m S L D : ℕ}

open LMTransfer

lemma slice_le (hs : S < n) : directed S ≤ intervals n := by
  rw [intervals_eq]
  have h : 0 ∈ range n := mem_range.mpr (by omega)
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) h)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hs))
  simp [hs]

lemma exact_le (H m S : ℕ) : N m S ≤ short H m S := by
  rw [partial_eq,size]
  exact card_le_card (full_subset H m S)

lemma slice_excess (hs : S < n) (H : ℕ) :
    directed S ≤ sumShort H S S ∧
    (sumShort H S S:ℝ)-directed S ≤ (total H n:ℝ)-intervals n := by
  refine ⟨sum_le_sum (fun i _ => exact_le H i S),?_⟩
  let E := fun a m D : ℕ => if a+D < n then (short H m D:ℝ)-N m D else 0
  have he (a m D) : 0 ≤ E a m D := by
    unfold E
    split
    · exact sub_nonneg.mpr (Nat.cast_le.mpr (exact_le H m D))
    exact le_rfl
  rw [intervals,LMTransfer.interval_count,total]
  push_cast
  rw [add_sub_add_left_eq_sub]
  apply le_trans (b:=∑ a ∈ range n, ∑ m ∈ range n, ∑ D ∈ range n, E a m D)
  · apply le_trans _ (single_le_sum (fun a _ => sum_nonneg fun m _ =>
      sum_nonneg fun D _ => he a m D) (mem_range.mpr (by omega : 0 < n)))
    rw [sumShort,directed,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (range_mono (show S+1 ≤ n by omega))
      (fun m _ _ => sum_nonneg fun D _ => he 0 m D))
    refine sum_le_sum fun m _ => ?_
    apply le_trans _ (single_le_sum (fun D _ => he 0 m D) (mem_range.mpr hs))
    simp [E,hs]
  simp only [← sum_sub_distrib]
  exact sum_le_sum fun a _ => sum_le_sum fun m _ => sum_le_sum fun D _ => by
    unfold E
    split <;> simp_all

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.slice_excess
