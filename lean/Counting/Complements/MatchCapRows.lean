import Counting.Complements.MatchRectangle

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut

open Real

private lemma ports_fst_count_le (T i a v : ℕ) (A : Word) :
    ((ports T i a A).map Prod.fst).count v ≤ (a :: A).count v := by
  induction A generalizing a with
  | nil => simp [ports]
  | cons b A ih =>
    unfold ports
    split_ifs
    · simp only [List.map_cons, List.count_cons, beq_iff_eq]
      have h := ih b
      simp only [List.count_cons, beq_iff_eq] at h
      omega
    · have h := ih b
      simp only [List.count_cons, beq_iff_eq] at h ⊢
      omega

private lemma ports_snd_count_le (T i a v : ℕ) (A : Word) :
    ((ports T i a A).map Prod.snd).count v ≤ A.count v := by
  induction A generalizing a with
  | nil => simp [ports]
  | cons b A ih =>
    unfold ports
    split_ifs
    · simp only [List.map_cons, List.count_cons, beq_iff_eq]
      have h := ih b
      omega
    · have h := ih b
      simp only [List.count_cons, beq_iff_eq]
      omega

private lemma layout_anchors_count_le {T i a v : ℕ} {A w : Word} {C : List Word}
    (h : Layout T i a A C w) : A.count v ≤ w.count v := by
  induction h with
  | nil => simp
  | gap _ _ _ _ ih =>
    simp only [List.count_append, List.count_cons, beq_iff_eq]
    omega
  | shut _ _ _ _ ih =>
    simp only [List.count_cons, beq_iff_eq]
    omega

private lemma sum_ite_eq_count {α : Type*} (f : α → ℕ) (v : ℕ) (l : List α) :
    (∑ x : Fin l.length, (((if f (l.get x) = v then 1 else 0) : ℕ) : ℝ)) =
      ((l.map f).count v : ℝ) := by
  induction l with
  | nil => simp
  | cons p R ih =>
    have h := Fin.sum_univ_succ (n := R.length)
      (fun x : Fin (p :: R).length => (((if f ((p :: R).get x) = v then 1 else 0) : ℕ) : ℝ))
    refine h.trans ?_
    simp only [List.get_cons_zero, List.map_cons, List.count_cons, beq_iff_eq, Nat.cast_add]
    have htail :
        (∑ i : Fin R.length, (((if f ((p :: R).get i.succ) = v then 1 else 0) : ℕ) : ℝ)) =
          ∑ x : Fin R.length, (((if f (R.get x) = v then 1 else 0) : ℕ) : ℝ) := rfl
    rw [htail, ih]
    split_ifs <;> simp [add_comm]

private lemma rowTotal_val_le_two_count {K t i v : ℕ} (hv : v ≠ K + 4) (w : Population K t) :
    rowTotal i w (fun a b => (if a = v then 1 else 0) + (if b = v then 1 else 0)) ≤
      2 * (w.val.count v : ℝ) := by
  unfold rowTotal portAt
  simp only [Nat.cast_add, Finset.sum_add_distrib]
  have h1 :
      (∑ x : Fin (matrix i w).n,
        (((if ((ports (K + 2) i (K + 4) (anchors i w)).get
            (Fin.cast (ports_length (spec i w)).symm x)).1 = v then 1 else 0) : ℕ) : ℝ)) =
        (((ports (K + 2) i (K + 4) (anchors i w)).map Prod.fst).count v : ℝ) := by
    have he := Fintype.sum_equiv (finCongr (ports_length (spec i w)).symm)
      (fun x : Fin (matrix i w).n =>
        (((if ((ports (K + 2) i (K + 4) (anchors i w)).get
            (Fin.cast (ports_length (spec i w)).symm x)).1 = v then 1 else 0) : ℕ) : ℝ))
      (fun x : Fin (ports (K + 2) i (K + 4) (anchors i w)).length =>
        (((if ((ports (K + 2) i (K + 4) (anchors i w)).get x).1 = v then 1 else 0) : ℕ) : ℝ))
      (fun _ => rfl)
    exact he.trans (sum_ite_eq_count Prod.fst v _)
  have h2 :
      (∑ x : Fin (matrix i w).n,
        (((if ((ports (K + 2) i (K + 4) (anchors i w)).get
            (Fin.cast (ports_length (spec i w)).symm x)).2 = v then 1 else 0) : ℕ) : ℝ)) =
        (((ports (K + 2) i (K + 4) (anchors i w)).map Prod.snd).count v : ℝ) := by
    have he := Fintype.sum_equiv (finCongr (ports_length (spec i w)).symm)
      (fun x : Fin (matrix i w).n =>
        (((if ((ports (K + 2) i (K + 4) (anchors i w)).get
            (Fin.cast (ports_length (spec i w)).symm x)).2 = v then 1 else 0) : ℕ) : ℝ))
      (fun x : Fin (ports (K + 2) i (K + 4) (anchors i w)).length =>
        (((if ((ports (K + 2) i (K + 4) (anchors i w)).get x).2 = v then 1 else 0) : ℕ) : ℝ))
      (fun _ => rfl)
    exact he.trans (sum_ite_eq_count Prod.snd v _)
  rw [h1, h2]
  have hanc : (anchors i w).count v ≤ w.val.count v := by
    have h := layout_anchors_count_le (v := v) (spec i w)
    simp only [List.count_append, List.count_singleton, beq_iff_eq, if_neg (Ne.symm hv),
      add_zero] at h
    exact h
  have hfst : ((ports (K + 2) i (K + 4) (anchors i w)).map Prod.fst).count v ≤ w.val.count v := by
    have h := ports_fst_count_le (K + 2) i (K + 4) v (anchors i w)
    simp only [List.count_cons, beq_iff_eq, if_neg (Ne.symm hv), add_zero] at h
    exact h.trans hanc
  have hsnd : ((ports (K + 2) i (K + 4) (anchors i w)).map Prod.snd).count v ≤ w.val.count v :=
    (ports_snd_count_le (K + 2) i (K + 4) v (anchors i w)).trans hanc
  have hnat :
      ((ports (K + 2) i (K + 4) (anchors i w)).map Prod.fst).count v +
        ((ports (K + 2) i (K + 4) (anchors i w)).map Prod.snd).count v ≤
        2 * w.val.count v := by omega
  exact_mod_cast hnat

private lemma gaps_count_le_of_le {K t v : ℕ} (hv : v ≤ K + 1) :
    (gaps K t).count v ≤ K := by
  cases v with
  | zero =>
    simp [gaps, greedyList_count, greedyCount]
  | succ j =>
    rw [stock_count t (by omega : j ≤ K)]
    omega

private lemma gaps_count_le {K t v : ℕ} (ht : t ≤ K) :
    (gaps K t).count v ≤ K := by
  by_cases h1 : v ≤ K + 1
  · exact gaps_count_le_of_le h1
  · by_cases h2 : v = K + 2
    · subst h2
      have hc : (gaps K t).count (K + 2) = t := by simp [gaps, greedyList_count, greedyCount]
      omega
    · have hc : (gaps K t).count v = 0 := by
        simp only [gaps, greedyList_count, greedyCount]
        split_ifs <;> omega
      omega

lemma rowTotal_val_le {K t i v : ℕ} (ht : t ≤ K) (hv : v ≠ K + 4) (w : Population K t) :
    rowTotal i w (fun a b => (if a = v then 1 else 0) + (if b = v then 1 else 0)) ≤
      2 * (K + 2 : ℝ) := by
  have hp : w.val.Perm (gaps K t) :=
    ((mem_validWords_iff _ (sorted K t) _).mp (valid w)).1
  have hcnt : w.val.count v ≤ K + 2 := by
    rw [hp.count_eq]
    exact (gaps_count_le ht).trans (by omega)
  exact (rowTotal_val_le_two_count hv w).trans (by exact_mod_cast Nat.mul_le_mul_left 2 hcnt)

lemma rowTotal_diag_le {K t i : ℕ} (hi : 2 ≤ i) (w : Population K t) :
    rowTotal i w (fun a b =>
      (if a = K + 3 - i then 1 else 0) + (if b = K + 3 - i then 1 else 0)) ≤
      2 * (K + 2 : ℝ) := by
  have hp : w.val.Perm (gaps K t) :=
    ((mem_validWords_iff _ (sorted K t) _).mp (valid w)).1
  have hcnt : w.val.count (K + 3 - i) ≤ K + 2 := by
    rw [hp.count_eq]
    exact (gaps_count_le_of_le (by omega : K + 3 - i ≤ K + 1)).trans (by omega)
  exact (rowTotal_val_le_two_count (by omega : K + 3 - i ≠ K + 4) w).trans
    (by exact_mod_cast Nat.mul_le_mul_left 2 hcnt)

theorem rowTotal_rowCap_le {K t i : ℕ} (hi : 2 ≤ i) (hu : 2 * i ≤ K + 2) (ht : t ≤ K)
    (w : Population K t) :
    rowTotal i w (rowCap (K + 3 - i)) ≤ 4 * (K + 2 : ℝ) := by
  let _ := hu
  have facts := port_facts (spec i w)
  let q := K + 3 - i
  have hsplit :
      rowTotal i w (rowCap q) ≤
        rowTotal i w (fun a b => (if a = q then 1 else 0) + (if b = q then 1 else 0)) +
          rowTotal i w (fun a b => (if a = q + 1 then 1 else 0) + (if b = q + 1 then 1 else 0)) := by
    unfold rowTotal
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hr : room (K + 2) i (portAt i w x).1 (portAt i w x).2 :=
      facts.1 _ (List.get_mem _ _)
    unfold room at hr
    have hpt :
        rowCap q (portAt i w x).1 (portAt i w x).2 ≤
          ((if (portAt i w x).1 = q then 1 else 0) + (if (portAt i w x).2 = q then 1 else 0)) +
          ((if (portAt i w x).1 = q + 1 then 1 else 0) + (if (portAt i w x).2 = q + 1 then 1 else 0)) := by
      unfold rowCap
      split_ifs <;> omega
    exact_mod_cast hpt
  have hq : rowTotal i w (fun a b => (if a = q then 1 else 0) + (if b = q then 1 else 0)) ≤
      2 * (K + 2 : ℝ) := rowTotal_diag_le hi w
  have hq1 : rowTotal i w (fun a b => (if a = q + 1 then 1 else 0) + (if b = q + 1 then 1 else 0)) ≤
      2 * (K + 2 : ℝ) := rowTotal_val_le ht (by unfold q; omega) w
  linarith

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.rowTotal_val_le
#print axioms SlotMatch.Cut.rowTotal_diag_le
#print axioms SlotMatch.Cut.rowTotal_rowCap_le
