import Counting.Complements.MatchApplication

namespace SlotMatch.Cut
open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold

private lemma no_three_le {T d : ℕ} (hd : d ≤ T + 1) {w : List ℕ}
    (hp : ∀ x ∈ w, 2 ≤ x) (ha : AdjOk T w) :
    triples d w = 0 := by
  match w with
  | [] | [_] | [_, _] => simp [triples]
  | a :: b :: c :: l =>
    have hc := hp c (by simp)
    have hab := ha.1
    rw [triples, if_neg (by omega : a + b + c ≠ d), zero_add,
      no_three_le hd (fun x hx => hp x (by simp [hx])) ha.2]

theorem stock_counts {K t : ℕ} {w : List ℕ} (hw : w ∈ validWords (K+2) (gaps K t)) :
    (segSums w).count (K+2) = t + doubles (K+2) w ∧ statistic K w = doubles (K+3) w := by
  obtain ⟨he, ha⟩ := (mem_validWords_iff _ (sorted K t) w).mp hw
  have hp (x) (hx : x ∈ w) : 2 ≤ x := by
    have h := List.count_pos_iff.mpr (he.mem_iff.mp hx)
    rw [gaps, greedyList_count] at h
    unfold greedyCount lmCap at h
    split_ifs at h <;> omega
  have hc : w.count (K+2) = t := by
    rw [he.count_eq]
    simp [gaps, greedyList_count, greedyCount]
  refine ⟨?_, ?_⟩
  · rw [short_band (by omega : K+2 < 2*(K+2)) (fun x hx => by have := hp x hx; omega) ha,
      no_three_le (by omega) hp ha, hc, add_zero]
  · rw [statistic, second_count hw, ← edge_split (K+2) hp]

private lemma pad_right_ok (T : ℕ) : ∀ w : List ℕ, AdjOk T (w ++ [T+2]) ↔ AdjOk T w
  | [] => by simp [AdjOk]
  | [a] => by
    simp only [List.cons_append, List.nil_append, AdjOk]
    exact ⟨fun _ => trivial, fun _ => ⟨by omega, trivial⟩⟩
  | a :: b :: l => by
    simp only [List.cons_append, AdjOk]
    exact and_congr_right fun _ => pad_right_ok T (b :: l)

theorem pad_ok (T : ℕ) (w : List ℕ) : AdjOk T ((T+2)::(w++[T+2])) ↔ AdjOk T w := by
  cases w with
  | nil =>
    simp only [List.nil_append, AdjOk]
    exact ⟨fun _ => trivial, fun _ => ⟨by omega, trivial⟩⟩
  | cons a l =>
    simp only [List.cons_append, AdjOk]
    exact ⟨fun h => (pad_right_ok T (a :: l)).mp h.2,
      fun h => ⟨by omega, (pad_right_ok T (a :: l)).mpr h⟩⟩

end SlotMatch.Cut
#print axioms SlotMatch.Cut.stock_counts
#print axioms SlotMatch.Cut.pad_ok
