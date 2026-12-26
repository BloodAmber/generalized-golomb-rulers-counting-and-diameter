import Counting.Complements.MatchProduct

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

private lemma edges_le_cons (u v a : ℕ) (l : List ℕ) :
    edges u v l ≤ edges u v (a :: l) := by
  cases l with
  | nil => simp [edges]
  | cons b t => simp [edges]

lemma edges_le_filter (p : ℕ → Bool) {u v : ℕ} (hu : p u = true) (hv : p v = true)
    (w : List ℕ) : edges u v w ≤ edges u v (w.filter p) := by
  match w with
  | [] => simp [edges]
  | [_] => simp [edges]
  | a :: b :: l =>
    have ih := edges_le_filter p hu hv (b :: l)
    by_cases ha : p a = true
    · by_cases hb : p b = true
      · rw [List.filter_cons_of_pos ha, List.filter_cons_of_pos hb]
        rw [List.filter_cons_of_pos hb] at ih
        simp only [edges]
        omega
      · have hbv : b ≠ v := fun h => hb (h ▸ hv)
        rw [List.filter_cons_of_pos ha]
        simp only [edges, hbv, and_false, ↓reduceIte, zero_add]
        exact ih.trans (edges_le_cons u v a _)
    · have hau : a ≠ u := fun h => ha (h ▸ hu)
      rw [List.filter_cons_of_neg ha]
      simp only [edges, hau, false_and, ↓reduceIte, zero_add]
      exact ih

private lemma edges_mixed_le_inside (q : ℕ) (l : List ℕ) :
    edges q (q + 1) l + edges (q + 1) q l ≤ inside (mixed q) l := by
  match l with
  | [] => simp [edges, inside]
  | [_] => simp [edges, inside, trail]
  | a :: b :: t =>
    have ih := edges_mixed_le_inside q (b :: t)
    simp only [edges, inside, trail] at ih ⊢
    have hm : (if a = q ∧ b = q + 1 then 1 else 0) +
        (if a = q + 1 ∧ b = q then 1 else 0) ≤ mixed q a b := by
      unfold mixed
      split_ifs <;> omega
    omega

private lemma trail_le_append (g : Fee) (x y : ℕ) (l : List ℕ) :
    trail g x l ≤ trail g x (l ++ [y]) := by
  induction l generalizing x with
  | nil => simp [trail]
  | cons a t ih =>
    simp only [List.cons_append, trail]
    exact Nat.add_le_add_left (ih a) _

private lemma inside_le_trail_append (g : Fee) (x y : ℕ) (l : List ℕ) :
    inside g l ≤ trail g x (l ++ [y]) := by
  cases l with
  | nil => simp [inside, trail]
  | cons a t =>
    simp only [inside, List.cons_append, trail]
    exact (trail_le_append g a y t).trans (Nat.le_add_left _ _)

theorem leftover_bound (hk : 6 ≤ K) (ht : t ≤ K) :
    (𝔼 w : Population K t, (leftover w : ℝ)) ≤ 4 * (exp 2 + 64) := by
  by_cases he : 2 ∣ K
  · let j := K / 2
    have hj : 0 < j := by unfold j; omega
    have hu : 2 * j < K + 2 := by unfold j; omega
    have hs : cuts (K + 1) \ cuts K = ∅ := by
      ext m
      simp only [mem_sdiff, cuts, mem_Icc, not_mem_empty, iff_false]
      omega
    have hnd : ¬ (2 ∣ K + 3) := by omega
    have hq : (K + 4) / 2 = K + 2 - j := by unfold j; omega
    have hle (w : Population K t) : (leftover w : ℝ) ≤ (residual (K + 2) j w.val : ℝ) := by
      exact_mod_cast (show leftover w ≤ residual (K + 2) j w.val by
        rw [leftover, hs, sum_empty, add_zero, SlotMatch.middle, if_neg hnd, hq, residual]
        exact edges_le_filter (fun a => decide (stage (K + 2) a < j + 1))
          (by simp only [decide_eq_true_eq, stage]; omega)
          (by simp only [decide_eq_true_eq, stage]; omega) w.val)
    refine (expect_le_expect fun w _ => hle w).trans ?_
    refine (residual_mean (by omega) hj hu).trans ?_
    have hdiv : (K : ℝ) / j ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (show K ≤ 2 * j by unfold j; omega)
    have h1 : exp 2 * ((K : ℝ) / j) ≤ 2 * exp 2 := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hdiv (exp_pos _).le
    linarith [exp_pos (2 : ℝ)]
  · let i := (K + 2) / 2
    have hi : 2 ≤ i := by unfold i; omega
    have hu : 2 * i ≤ K + 2 := by unfold i; omega
    have hd : 2 ∣ K + 3 := by omega
    have hs : cuts (K + 1) \ cuts K = {i + 1} := by
      ext m
      simp only [mem_sdiff, cuts, mem_Icc, mem_singleton]
      unfold i
      omega
    have hq1 : i + 1 = K + 2 - i := by unfold i; omega
    have hq2 : K + 4 - (i + 1) = (K + 2 - i) + 1 := by unfold i; omega
    have hle (w : Population K t) : (leftover w : ℝ) ≤ (mixedCount i w : ℝ) := by
      exact_mod_cast (show leftover w ≤ mixedCount i w by
        rw [leftover, SlotMatch.middle, if_pos hd, zero_add, hs, sum_singleton,
          primary, boundary, hq2, hq1, mixedCount]
        have h1 := edges_le_filter (fun a => decide (stage (K + 2) a < i + 1))
          (u := K + 2 - i) (v := K + 2 - i + 1)
          (by simp only [decide_eq_true_eq, stage]; unfold i; omega)
          (by simp only [decide_eq_true_eq, stage]; unfold i; omega) w.val
        have h2 := edges_le_filter (fun a => decide (stage (K + 2) a < i + 1))
          (u := K + 2 - i + 1) (v := K + 2 - i)
          (by simp only [decide_eq_true_eq, stage]; unfold i; omega)
          (by simp only [decide_eq_true_eq, stage]; unfold i; omega) w.val
        exact (Nat.add_le_add h1 h2).trans
          ((edges_mixed_le_inside (K + 2 - i) _).trans
            (inside_le_trail_append (mixed (K + 2 - i)) (K + 4) (K + 4) _)))
    refine (expect_le_expect fun w _ => hle w).trans ?_
    refine (mixed_bound ht hi hu).trans ?_
    have hdiv : (K : ℝ) / i ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (show K ≤ 2 * i by unfold i; omega)
    have h1 : 64 * ((K : ℝ) / i) ≤ 128 := by linarith
    linarith [exp_pos (2 : ℝ)]

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.leftover_bound
