import Counting.Complements.MatchScreenMean
import Counting.Complements.BandFrozen

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut

private lemma stage_lt_iff_not_late {T i x : ℕ} (hi : 0 < i) :
    stage T x < i ↔ ¬ late T i x := by
  unfold stage late
  omega

private lemma layout_early {T i a : ℕ} {A w : Word} {C : List Word} (hi : 0 < i)
    (h : Layout T i a A C w) : early T i w = A := by
  induction h with
  | nil => simp [early]
  | @gap a b A L w C hb _ hl _ ih =>
    have hL : early T i L = [] := by
      unfold early
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp [stage_lt_iff_not_late hi, hl.1 x hx]
    have hbi : stage T b < i := (stage_lt_iff_not_late hi).mpr hb
    unfold early at hL ih ⊢
    rw [List.filter_append, hL, List.nil_append, List.filter_cons_of_pos (by simpa using hbi), ih]
  | @shut a b A w C hb _ _ _ ih =>
    have hbi : stage T b < i := (stage_lt_iff_not_late hi).mpr hb
    unfold early at ih ⊢
    rw [List.filter_cons_of_pos (by simpa using hbi), ih]

private def portSum (v : ℕ) (R : List (ℕ × ℕ)) : ℝ :=
  ∑ x : Fin R.length,
    (bit (decide ((R.get x).1 = v)) : ℝ) *
    (bit (decide ((R.get x).2 = v)) : ℝ)

private lemma portSum_cons (v : ℕ) (p : ℕ × ℕ) (R : List (ℕ × ℕ)) :
    portSum v (p :: R) = (if p.1 = v ∧ p.2 = v then (1 : ℝ) else 0) + portSum v R := by
  have h := Fin.sum_univ_succ (n := R.length)
    (fun x : Fin (p :: R).length =>
      (bit (decide (((p :: R).get x).1 = v)) : ℝ) *
      (bit (decide (((p :: R).get x).2 = v)) : ℝ))
  change portSum v (p :: R) = _ at h
  rw [h]
  congr 1
  · unfold bit
    simp only [List.get_cons_zero]
    split_ifs <;> simp_all

private lemma ports_both_sum {T i : ℕ} (hi : i ≤ T) (a : ℕ) (A : Word) :
    portSum (T+1-i) (ports T i a A) = (edges (T+1-i) (T+1-i) (a :: A) : ℝ) := by
  induction A generalizing a with
  | nil => simp [ports, portSum, edges]
  | cons b A ih =>
    by_cases hr : room T i a b
    · rw [ports, if_pos hr, portSum_cons, ih b, edges]
      simp
    · have hne : ¬ (a = T + 1 - i ∧ b = T + 1 - i) := by
        rintro ⟨rfl, rfl⟩
        apply hr
        unfold room
        omega
      rw [ports, if_neg hr, ih b, edges, if_neg hne, zero_add]

private lemma edges_cons_ne {v a : ℕ} (ha : a ≠ v) (w : Word) :
    edges v v (a :: w) = edges v v w := by
  cases w with
  | nil => simp [edges]
  | cons b w => simp [edges, ha]

private lemma edges_append_ne {v a : ℕ} (ha : a ≠ v) (w : Word) :
    edges v v (w ++ [a]) = edges v v w := by
  induction w with
  | nil => simp [edges]
  | cons x w ih =>
    cases w with
    | nil => simp [edges, ha]
    | cons y w =>
      simpa [edges] using ih

lemma both_rows {K t j : ℕ} (hj : 0 < j) (hu : 2*(j+1) ≤ K+2) (u : Population K t) :
    let F := flags (K+2) (j+1) (ports (K+2) (j+1) (K+4) (anchors (j+1) u)) (parts (j+1) u)
      (ports_length (spec (j+1) u))
    Flags.both F.a F.b = (edges (K+2-j) (K+2-j) (early (K+2) (j+1) u.val) : ℝ) := by
  intro F
  have hv : K + 2 + 1 - (j + 1) = K + 2 - j := by omega
  have hcast : Flags.both F.a F.b =
      portSum (K+2+1-(j+1)) (ports (K+2) (j+1) (K+4) (anchors (j+1) u)) := by
    unfold Flags.both F flags portSum
    exact Fintype.sum_equiv (finCongr (ports_length (spec (j+1) u)).symm) _ _ (fun _ => rfl)
  rw [hcast, ports_both_sum (by omega : j + 1 ≤ K + 2), hv]
  have hanc : anchors (j+1) u = early (K+2) (j+1) u.val ++ [K+4] := by
    have h := layout_early (by omega : 0 < j + 1) (spec (j+1) u)
    rw [← h]
    have hst : stage (K+2) (K+4) < j + 1 := by unfold stage; omega
    simp [early, List.filter_append, hst]
  rw [hanc, edges_cons_ne (by omega : K + 4 ≠ K + 2 - j),
    edges_append_ne (by omega : K + 4 ≠ K + 2 - j)]

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.both_rows
