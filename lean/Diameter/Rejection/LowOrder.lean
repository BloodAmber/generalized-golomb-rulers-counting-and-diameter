import Foundations.Adjacency

namespace Sharpness
open Adjacency

theorem low_order_mergeOrder (T : Nat) :
    ∀ (ls hs : List Item),
      (∀ y ∈ hs, 2 * y.1 ≥ T) →
      ls.Pairwise (fun a b => a.1 ≥ b.1) →
      (mergeOrder T ls hs).Pairwise (fun x y => 2 * x.1 < T → 2 * y.1 < T → y.1 ≤ x.1)
  | [], hs, hhigh, _ => by
    simp only [mergeOrder]
    induction hs with
    | nil => exact List.Pairwise.nil
    | cons h hs' ih =>
      rw [List.pairwise_cons]
      refine ⟨?_, ih (fun y hy => hhigh y (by simp [hy]))⟩
      intro y _ hh _
      have := hhigh h (by simp)
      omega
  | l :: ls, [], _, hls_dec => by
    simp only [mergeOrder]
    exact hls_dec.imp (fun h _ _ => h)
  | l :: ls, h :: hs, hhigh, hls_dec => by
    rw [mergeOrder]
    rw [List.pairwise_cons] at hls_dec
    split
    · rw [List.pairwise_cons]
      refine ⟨?_, low_order_mergeOrder T ls (h :: hs) hhigh hls_dec.2⟩
      intro y hy _ hy_low
      have hy' := (mergeOrder_perm T ls (h :: hs)).mem_iff.mp hy
      rw [List.mem_append] at hy'
      rcases hy' with hyls | hyhs
      · exact hls_dec.1 y hyls
      · have := hhigh y hyhs
        omega
    · rw [List.pairwise_cons]
      refine ⟨?_, low_order_mergeOrder T (l :: ls) hs
        (fun y hy => hhigh y (by simp [hy])) (List.pairwise_cons.mpr hls_dec)⟩
      intro y _ hh_low _
      have := hhigh h (by simp)
      omega
termination_by ls hs => ls.length + hs.length

theorem low_order (T : Nat) {ws : List Nat} (hs : ws.Pairwise (· ≤ ·)) :
    (mkOrder T ws).Pairwise (fun x y => 2 * x.1 < T → 2 * y.1 < T → y.1 ≤ x.1) := by
  unfold mkOrder
  have hpw := zipIdx_pairwise_fst hs 0
  refine low_order_mergeOrder T _ _ ?_ ?_
  · intro y hy
    rw [List.mem_filter] at hy
    simpa using hy.2
  · exact pairwise_reverse_ge (hpw.filter _)

end Sharpness

#print axioms Sharpness.low_order
