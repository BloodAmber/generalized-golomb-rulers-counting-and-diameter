import Counting.Complements.MatchRectangle
import Counting.Complements.MatchProjected

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

lemma layout_count_sum {a : ℕ} {A w : Word} {C : List Word}
    (h : Layout T i a A C w) (v : ℕ) :
    ∑ y : Fin C.length, (C.get y).count v ≤ w.count v := by
  induction h with
  | nil => simp
  | @gap a b A L w C hb hr hl ht ih =>
    have he : ∑ y : Fin (L :: C).length, ((L :: C).get y).count v =
        L.count v + ∑ y : Fin C.length, (C.get y).count v :=
      Fin.sum_univ_succ (n := C.length) fun y : Fin (L :: C).length =>
        ((L :: C).get y).count v
    rw [he, List.count_append, List.count_cons]
    omega
  | shut _ _ _ _ ih =>
    simp only [List.count_cons]
    omega

lemma parts_count_sum_le (i v : ℕ) (w : Population K t) :
    ∑ y : Fin (matrix i w).n, ((parts i w).get y).count v ≤ w.val.count v := by
  by_cases hv : v = K + 4
  · subst hv
    have hl := (port_facts (spec i w)).2
    have hzero : ∀ y : Fin (matrix i w).n, ((parts i w).get y).count (K + 4) = 0 := by
      intro y
      rw [List.count_eq_zero]
      intro hmem
      have hlate := hl ((parts i w).get y) (List.get_mem _ _) (K + 4) hmem
      unfold late at hlate
      omega
    simp only [hzero, sum_const_zero, Nat.zero_le]
  · have h := layout_count_sum (spec i w) v
    simp only [List.count_append, List.count_singleton, beq_iff_eq, if_neg (Ne.symm hv),
      add_zero] at h
    exact h

lemma colTotal_count_le (i v : ℕ) (w : Population K t) :
    colTotal i w (fun l => l.count v) ≤ (w.val.count v : ℝ) := by
  unfold colTotal
  exact_mod_cast parts_count_sum_le i v w

lemma pop_count_eq {j : ℕ} (hj : j ≤ K) (w : Population K t) :
    w.val.count (j + 1) = j := by
  obtain ⟨p, _⟩ := (mem_validWords_iff _ (sorted K t) _).mp (valid w)
  rw [p.count_eq, stock_count t hj]

lemma lowEnd_le_count (i : ℕ) (l : Word) :
    lowEnd i l ≤ l.count i := by
  unfold lowEnd
  split_ifs with h
  · rcases h with hh | hl
    · exact List.count_pos_iff.mpr (List.mem_of_mem_head? hh)
    · exact List.count_pos_iff.mpr (List.mem_of_mem_getLast? hl)
  · exact Nat.zero_le _

lemma colTotal_lowEnd (hi : 2 ≤ i) (hu : 2 * i ≤ K + 2) (w : Population K t) :
    colTotal i w (lowEnd i) ≤ (i : ℝ) := by
  have h1 : colTotal i w (lowEnd i) ≤ colTotal i w (fun l => l.count i) := by
    unfold colTotal
    exact sum_le_sum fun y _ => by exact_mod_cast lowEnd_le_count i ((parts i w).get y)
  have h2 := colTotal_count_le i i w
  have hcnt : w.val.count i = i - 1 := by
    have heq : i = (i - 1) + 1 := by omega
    rw [heq]
    exact pop_count_eq (by omega) w
  have h3 : (w.val.count i : ℝ) ≤ (i : ℝ) := by
    rw [hcnt]
    exact_mod_cast Nat.sub_le i 1
  exact h1.trans (h2.trans h3)

private lemma mem_le_succ_count {T i x : ℕ} {l : Word}
    (hl : ∀ z ∈ l, late T i z) (hx : x ∈ l) :
    (if x ≤ i + 1 then 1 else 0) ≤ l.count i + l.count (i + 1) := by
  split_ifs with hle
  · have hlate := hl x hx
    unfold late at hlate
    have hcase : x = i ∨ x = i + 1 := by omega
    rcases hcase with rfl | rfl
    · have hp : 1 ≤ l.count x := List.count_pos_iff.mpr hx
      omega
    · have hp : 1 ≤ l.count (i + 1) := List.count_pos_iff.mpr hx
      omega
  · exact Nat.zero_le _

lemma colCap_le_count {T i : ℕ} {l : Word} (hl : ∀ x ∈ l, late T i x) :
    colCap T i l ≤ 2 * (l.count i + l.count (i + 1)) + (if 2 * i = T then 1 else 0) := by
  cases l with
  | nil => simp [colCap]
  | cons x xs =>
    have h1 := mem_le_succ_count hl (show x ∈ x :: xs by simp)
    have h2 := mem_le_succ_count hl (List.getLast_mem (show x :: xs ≠ [] by simp))
    simp only [colCap]
    omega

lemma colTotal_colCap (hi : 2 ≤ i) (hu : 2 * i ≤ K + 2) (w : Population K t) :
    colTotal i w (colCap (K + 2) i) ≤
      4 * (i : ℝ) + (if 2 * i = K + 2 then ((matrix i w).n : ℝ) else 0) := by
  have hl := (port_facts (spec i w)).2
  have hsum_nat : ∑ y : Fin (matrix i w).n, colCap (K + 2) i ((parts i w).get y) ≤
      2 * (w.val.count i + w.val.count (i + 1)) +
        (if 2 * i = K + 2 then (matrix i w).n else 0) := by
    calc
      ∑ y : Fin (matrix i w).n, colCap (K + 2) i ((parts i w).get y)
        ≤ ∑ y : Fin (matrix i w).n,
            (2 * (((parts i w).get y).count i + ((parts i w).get y).count (i + 1)) +
              (if 2 * i = K + 2 then 1 else 0)) :=
          sum_le_sum fun y _ => colCap_le_count (hl _ (List.get_mem _ _))
      _ = 2 * ((∑ y : Fin (matrix i w).n, ((parts i w).get y).count i) +
              (∑ y : Fin (matrix i w).n, ((parts i w).get y).count (i + 1))) +
            (if 2 * i = K + 2 then (matrix i w).n else 0) := by
          rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_fin, smul_eq_mul]
          split_ifs <;> simp
      _ ≤ 2 * (w.val.count i + w.val.count (i + 1)) +
            (if 2 * i = K + 2 then (matrix i w).n else 0) := by
          have hi1 := parts_count_sum_le i i w
          have hi2 := parts_count_sum_le i (i + 1) w
          omega
  have hcnt1 : w.val.count i = i - 1 := by
    have heq : i = (i - 1) + 1 := by omega
    rw [heq]
    exact pop_count_eq (by omega) w
  have hcnt2 : w.val.count (i + 1) = i := pop_count_eq (by omega) w
  have hbound : ∑ y : Fin (matrix i w).n, colCap (K + 2) i ((parts i w).get y) ≤
      4 * i + (if 2 * i = K + 2 then (matrix i w).n else 0) := by
    omega
  have hreal : colTotal i w (colCap (K + 2) i) ≤
      ((4 * i + (if 2 * i = K + 2 then (matrix i w).n else 0) : ℕ) : ℝ) := by
    unfold colTotal
    exact_mod_cast hbound
  refine hreal.trans (le_of_eq ?_)
  split_ifs <;> push_cast <;> ring

lemma colTotal_count_comp (hi : 2 ≤ i) (hu : 2 * i ≤ K + 2) (w : Population K t) :
    colTotal i w (fun l => l.count (K + 2 - i)) ≤ (K : ℝ) + 2 := by
  have h1 := colTotal_count_le i (K + 2 - i) w
  have hcnt : w.val.count (K + 2 - i) = K + 1 - i := by
    have heq : K + 2 - i = (K + 1 - i) + 1 := by omega
    rw [heq]
    exact pop_count_eq (by omega) w
  have h2 : (w.val.count (K + 2 - i) : ℝ) ≤ (K : ℝ) + 2 := by
    rw [hcnt]
    have hnat : K + 1 - i ≤ K + 2 := by omega
    exact_mod_cast hnat
  exact h1.trans h2

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.layout_count_sum
#print axioms SlotMatch.Cut.parts_count_sum_le
#print axioms SlotMatch.Cut.colTotal_count_le
#print axioms SlotMatch.Cut.colTotal_lowEnd
#print axioms SlotMatch.Cut.colCap_le_count
#print axioms SlotMatch.Cut.colTotal_colCap
#print axioms SlotMatch.Cut.colTotal_count_comp
