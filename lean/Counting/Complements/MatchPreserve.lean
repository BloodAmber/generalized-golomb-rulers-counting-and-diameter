import Counting.Complements.MatchExplicit

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut

private def pairFee (x y : ℕ) : Fee := fun a b => if a = x ∧ b = y then 1 else 0

private lemma inside_pairFee (x y : ℕ) (w : Word) :
    inside (pairFee x y) w = edges x y w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b l =>
      rw [inside, trail, edges]
      exact congrArg (_ + ·) ih

private lemma pairFee_count {T x y : ℕ} (hx : x ≠ T + 2) (hy : y ≠ T + 2) (w : Word) :
    trail (pairFee x y) (T + 2) (w ++ [T + 2]) = edges x y w := by
  rw [padded (pairFee x y) (fun b => by simp [pairFee, hx.symm])
    (fun a => by simp [pairFee, hy.symm]), inside_pairFee]

private lemma early_pad (T j : ℕ) (w : Word) :
    early T (j + 1) (w ++ [T + 2]) = early T (j + 1) w ++ [T + 2] := by
  have hst : stage T (T + 2) < j + 1 := by
    unfold stage
    omega
  simp [early, List.filter_append, hst]

private lemma layout_early_le {T i k a : ℕ} {A u : Word} {C : List Word}
    (hk : k ≤ i) (h : Layout T i a A C u) :
    early T k u = early T k A := by
  induction h with
  | nil => simp [early]
  | @gap a b A L w C _ _ hl _ ih =>
    have hL : early T k L = [] := by
      unfold early
      rw [List.filter_eq_nil_iff]
      intro x hx
      have hlate := hl.1 x hx
      unfold late at hlate
      unfold stage
      simp only [decide_eq_true_eq]
      omega
    unfold early at hL ih ⊢
    rw [List.filter_append, hL, List.nil_append, List.filter_cons, List.filter_cons, ih]
  | @shut a b A w C _ _ _ _ ih =>
    unfold early at ih ⊢
    rw [List.filter_cons, List.filter_cons, ih]

private lemma trail_early_ge {T i j a : ℕ} {A u : Word} {C : List Word}
    (hij : i ≤ j) (hu : 2 * j ≤ T) (h : Layout T i a A C u) :
    trail (pairFee (T - j) (T - j)) a (early T (j + 1) u) =
      fixed (pairFee (T - j) (T - j)) T i a A +
      (C.map (fun L => inside (pairFee (T - j) (T - j)) (early T (j + 1) L))).sum := by
  induction h with
  | nil => simp [early, trail, fixed]
  | @gap a b A L w C hb hr _ _ ih =>
    have hsb : stage T b < j + 1 := by
      unfold late at hb
      unfold stage
      omega
    have hea : early T (j + 1) (L ++ b :: w) = early T (j + 1) L ++ b :: early T (j + 1) w := by
      unfold early
      rw [List.filter_append, List.filter_cons_of_pos (by simpa using hsb)]
    have hrim : rim (pairFee (T - j) (T - j)) a b (early T (j + 1) L) = 0 := by
      unfold room at hr
      have ha : a ≠ T - j := by omega
      have hb' : b ≠ T - j := by omega
      cases early T (j + 1) L with
      | nil => simp [rim, pairFee, ha]
      | cons x xs => simp [rim, pairFee, ha, hb']
    rw [hea, trail_gap, hrim, ih, fixed, if_pos hr, List.map_cons, List.sum_cons]
    omega
  | @shut a b A w C hb hr _ _ ih =>
    have hsb : stage T b < j + 1 := by
      unfold late at hb
      unfold stage
      omega
    have hea : early T (j + 1) (b :: w) = b :: early T (j + 1) w := by
      unfold early
      rw [List.filter_cons_of_pos (by simpa using hsb)]
    rw [hea, trail, ih, fixed, if_neg hr]
    omega

lemma preserve_triple {K t i j : ℕ} (hi : 2*i ≤ K+2) (hj : 0 < j) (hu : 2*j ≤ K+2)
    (p : ∀ n, Shuffle n) (w : Population K t) :
    let v := (move hi p w).val
    edges j (K+2-j) v = edges j (K+2-j) w.val ∧
    edges (K+2-j) j v = edges (K+2-j) j w.val ∧
    residual (K+2) j v = residual (K+2) j w.val := by
  intro v
  have h := spec i w
  have g : Layout (K+2) i (K+4) (anchors i w) (reorder (parts i w) p) (v ++ [K+4]) :=
    (movable hi p w).choose_spec
  have hp := reorder_perm (parts i w) p
  refine ⟨?_, ?_, ?_⟩
  · have e := same_charge (pairFee j (K+2-j)) hi (by
      intro a b ha hb hz
      unfold pairFee
      split_ifs <;> omega) h g hp
    rwa [pairFee_count (by omega) (by omega), pairFee_count (by omega) (by omega)] at e
  · have e := same_charge (pairFee (K+2-j) j) hi (by
      intro a b ha hb hz
      unfold pairFee
      split_ifs <;> omega) h g hp
    rwa [pairFee_count (by omega) (by omega), pairFee_count (by omega) (by omega)] at e
  · by_cases hji : j < i
    · have hv := layout_early_le (k := j + 1) (by omega) g
      have hw := layout_early_le (k := j + 1) (by omega) h
      have he : early (K+2) (j+1) v = early (K+2) (j+1) w.val :=
        List.append_cancel_right (by rw [← early_pad, ← early_pad, hv, hw])
      unfold residual
      rw [he]
    · have hv := trail_early_ge (by omega : i ≤ j) hu g
      have hw := trail_early_ge (by omega : i ≤ j) hu h
      have he : trail (pairFee (K+2-j) (K+2-j)) (K+4) (early (K+2) (j+1) (v ++ [K+4])) =
          trail (pairFee (K+2-j) (K+2-j)) (K+4) (early (K+2) (j+1) (w.val ++ [K+4])) := by
        rw [hv, hw, (hp.map _).sum_eq]
      rw [early_pad, early_pad,
        pairFee_count (T := K+2) (by omega) (by omega),
        pairFee_count (T := K+2) (by omega) (by omega)] at he
      exact he

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.preserve_triple
