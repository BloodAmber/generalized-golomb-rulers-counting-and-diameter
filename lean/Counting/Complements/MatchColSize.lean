import Counting.Complements.MatchOverlap

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

private def colHead (i : ℕ) (C : List Word) : ℕ :=
  ∑ y : Fin C.length, bit (decide ((C.get y).head? = some i))

private def colLast (i : ℕ) (C : List Word) : ℕ :=
  ∑ y : Fin C.length, bit (decide ((C.get y).getLast? = some i))

private lemma colHead_cons (i : ℕ) (L : Word) (C : List Word) :
    colHead i (L :: C) = bit (decide (L.head? = some i)) + colHead i C :=
  Fin.sum_univ_succ (n := C.length) fun y : Fin (L :: C).length =>
    bit (decide (((L :: C).get y).head? = some i))

private lemma colLast_cons (i : ℕ) (L : Word) (C : List Word) :
    colLast i (L :: C) = bit (decide (L.getLast? = some i)) + colLast i C :=
  Fin.sum_univ_succ (n := C.length) fun y : Fin (L :: C).length =>
    bit (decide (((L :: C).get y).getLast? = some i))

private lemma edges_cons_le (u v b : ℕ) (w : Word) :
    edges u v w ≤ edges u v (b :: w) := by
  cases w with
  | nil => simp [edges]
  | cons c l => simp only [edges]; omega

private lemma edges_append_cons_le (u v b : ℕ) (L w : Word) :
    edges u v L + edges u v w ≤ edges u v (L ++ b :: w) := by
  induction L with
  | nil => simpa [edges] using edges_cons_le u v b w
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [edges, zero_add, List.singleton_append]
      exact (edges_cons_le u v b w).trans (edges_cons_le u v x (b :: w))
    | cons y l =>
      simp only [List.cons_append, edges] at ih ⊢
      omega

private lemma hits_cons_le (T i b : ℕ) (w : Word) :
    hits T i w ≤ hits T i (b :: w) := by
  unfold hits
  split_ifs <;> linarith [edges_cons_le i (T - i) b w, edges_cons_le (T - i) i b w]

private lemma hits_append_cons_le (T i b : ℕ) (L w : Word) :
    hits T i L + hits T i w ≤ hits T i (L ++ b :: w) := by
  unfold hits
  split_ifs <;> linarith [edges_append_cons_le i (T - i) b L w,
    edges_append_cons_le (T - i) i b L w]

private lemma edges_append_singleton_ne {u v a : ℕ} (ha : a ≠ v) (w : Word) :
    edges u v (w ++ [a]) = edges u v w := by
  induction w with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => simp [edges, ha]
    | cons y l => simpa [edges] using ih

private lemma chunk_head {T i : ℕ} {L : Word} (hl : chunk T i L) :
    L.count i ≤ bit (decide (L.head? = some i)) + edges (T - i) i L := by
  induction L with
  | nil => simp [bit, edges]
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [List.count_singleton, beq_iff_eq, List.head?_cons, Option.some.injEq,
        bit, decide_eq_true_eq, edges, add_zero]
      split_ifs <;> omega
    | cons y l =>
      have hx : late T i x := hl.1 x (by simp)
      have hxy : T ≤ x + y := hl.2.1
      have hsub : chunk T i (y :: l) := ⟨fun z hz => hl.1 z (by simp [hz]), hl.2.2⟩
      have hih := ih hsub
      simp only [List.count_cons, beq_iff_eq, List.head?_cons, Option.some.injEq,
        bit, decide_eq_true_eq, edges] at hih ⊢
      unfold late at hx
      split_ifs <;> omega

private lemma chunk_last {T i : ℕ} {L : Word} (hl : chunk T i L) :
    L.count i ≤ bit (decide (L.getLast? = some i)) + edges i (T - i) L := by
  induction L with
  | nil => simp [bit, edges]
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [List.count_singleton, beq_iff_eq, List.getLast?_singleton, Option.some.injEq,
        bit, decide_eq_true_eq, edges, add_zero]
      split_ifs <;> omega
    | cons y l =>
      have hy : late T i y := hl.1 y (by simp)
      have hxy : T ≤ x + y := hl.2.1
      have hsub : chunk T i (y :: l) := ⟨fun z hz => hl.1 z (by simp [hz]), hl.2.2⟩
      have hih := ih hsub
      rw [List.count_cons, List.getLast?_cons_cons, edges]
      simp only [beq_iff_eq]
      unfold late at hy
      split_ifs <;> omega

private lemma col_size_layout {a : ℕ} {A w : Word} {C : List Word}
    (hu : 2 * i ≤ T) (h : Layout T i a A C w) :
    colHead i C ≤ w.count i ∧ colLast i C ≤ w.count i ∧
      2 * w.count i ≤ colHead i C + colLast i C + 2 * hits T i w := by
  induction h with
  | nil => simp [colHead, colLast]
  | @gap a b A L w C hb _ hl _ ih =>
    have hbi : b ≠ i := by
      rintro rfl
      exact hb ⟨le_rfl, by omega⟩
    have hcnt : (L ++ b :: w).count i = L.count i + w.count i := by
      simp [List.count_append, List.count_cons, hbi]
    have h1 : bit (decide (L.head? = some i)) ≤ L.count i := by
      by_cases hx : L.head? = some i
      · simp only [bit, decide_eq_true_eq, if_pos hx]
        exact List.count_pos_iff.mpr (List.mem_of_mem_head? hx)
      · simp [bit, hx]
    have h2 : bit (decide (L.getLast? = some i)) ≤ L.count i := by
      by_cases hx : L.getLast? = some i
      · simp only [bit, decide_eq_true_eq, if_pos hx]
        exact List.count_pos_iff.mpr (List.mem_of_mem_getLast? hx)
      · simp [bit, hx]
    have hL : 2 * L.count i ≤
        bit (decide (L.head? = some i)) + bit (decide (L.getLast? = some i)) + 2 * hits T i L := by
      have hh := chunk_head hl
      have hl' := chunk_last hl
      unfold hits
      split_ifs with heq
      · have hti : T - i = i := by omega
        rw [hti] at hh hl' ⊢
        omega
      · omega
    have hhits := hits_append_cons_le T i b L w
    rw [colHead_cons, colLast_cons, hcnt]
    omega
  | @shut a b A w C hb _ _ _ ih =>
    have hbi : b ≠ i := by
      rintro rfl
      exact hb ⟨le_rfl, by omega⟩
    have hcnt : (b :: w).count i = w.count i := by simp [List.count_cons, hbi]
    have hhits := hits_cons_le T i b w
    rw [hcnt]
    omega

lemma col_size {K t j : ℕ} (hj : 0 < j) (hu : 2*(j+1) ≤ K+2) (w : Population K t) :
    let F := labels (j+1) w;
    Flags.size F.u ≤ (j:ℝ) ∧ Flags.size F.v ≤ (j:ℝ) ∧
    2*(j:ℝ) ≤ Flags.size F.u + Flags.size F.v + 2*(hits (K+2) (j+1) w.val:ℝ) := by
  have _ := hj
  have ⟨h1, h2, h3⟩ := col_size_layout hu (spec (j+1) w)
  obtain ⟨p, _⟩ := (mem_validWords_iff _ (sorted K t) _).mp (valid w)
  have hcnt : (w.val ++ [K+4]).count (j+1) = j := by
    rw [List.count_append, p.count_eq, stock_count t (by omega)]
    simp only [List.count_singleton, beq_iff_eq, if_neg (by omega : K+4 ≠ j+1), add_zero]
  have hhits : hits (K+2) (j+1) (w.val ++ [K+4]) = hits (K+2) (j+1) w.val := by
    unfold hits
    rw [edges_append_singleton_ne (by omega : K+4 ≠ K+2-(j+1)),
      edges_append_singleton_ne (by omega : K+4 ≠ j+1)]
  rw [hcnt] at h1 h2 h3
  rw [hhits] at h3
  have hu_eq : Flags.size (labels (j+1) w).u = (colHead (j+1) (parts (j+1) w) : ℝ) := by
    simp [Flags.size, labels, flags, colHead]
  have hv_eq : Flags.size (labels (j+1) w).v = (colLast (j+1) (parts (j+1) w) : ℝ) := by
    simp [Flags.size, labels, flags, colLast]
  dsimp only
  rw [hu_eq, hv_eq]
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.col_size
