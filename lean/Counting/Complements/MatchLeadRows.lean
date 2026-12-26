import Counting.Complements.MatchProduct

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut

def leadFlags {K t : ℕ} (i : ℕ) (w : Population K t) :=
  flags (K+3) i (ports (K+2) i (K+4) (anchors i w)) (parts i w)
    (ports_length (spec i w))

private def pair (x y : ℕ) : Fee := fun u v => if u = x ∧ v = y then 1 else 0

private lemma inside_pair (x y : ℕ) (w : Word) : inside (pair x y) w = edges x y w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b l =>
      simp only [inside, trail, edges, pair] at ih ⊢
      omega

private lemma pair_count {T x y : ℕ} (hx : x ≠ T + 2) (hy : y ≠ T + 2) (w : Word) :
    trail (pair x y) (T + 2) (w ++ [T + 2]) = edges x y w := by
  rw [padded (T := T) (pair x y)
    (fun v => by unfold pair; split_ifs <;> omega)
    (fun u => by unfold pair; split_ifs <;> omega), inside_pair]

private lemma inside_pair_late {T i x y : ℕ} {L : Word} (hx : ¬ late T i x)
    (hl : ∀ z ∈ L, late T i z) : inside (pair x y) L = 0 := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    cases L with
    | nil => rfl
    | cons v L =>
      have hu := hl u (by simp)
      have h0 : pair x y u v = 0 := by
        unfold pair
        split_ifs with h
        · exact absurd (h.1 ▸ hu) hx
        · rfl
      rw [inside, trail, h0, zero_add]
      exact ih (fun z hz => hl z (by simp [hz]))

private lemma sum_bit_eq_count {α : Type*} (f : α → ℕ) (v : ℕ) (l : List α) :
    (∑ x : Fin l.length, (bit (decide (f (l.get x) = v)) : ℝ)) = ((l.map f).count v : ℝ) := by
  induction l with
  | nil => simp
  | cons p R ih =>
    have h := Fin.sum_univ_succ (n := R.length)
      (fun x : Fin (p :: R).length => (bit (decide (f ((p :: R).get x) = v)) : ℝ))
    refine h.trans ?_
    simp only [List.get_cons_zero, List.map_cons, List.count_cons, beq_iff_eq, Nat.cast_add]
    have htail : (∑ i : Fin R.length, (bit (decide (f ((p :: R).get i.succ) = v)) : ℝ)) =
        ∑ x : Fin R.length, (bit (decide (f (R.get x) = v)) : ℝ) := rfl
    rw [htail, ih]
    unfold bit
    split_ifs <;> simp_all [add_comm]

private lemma layout_lead_right_count {T i a : ℕ} {A w : Word} {C : List Word}
    (hi : 2 ≤ i) (hu : 2 * i ≤ T) (ha : ¬ late T i a) (h : Layout T i a A C w) :
    ((ports T i a A).map Prod.snd).count (T + 2 - i) +
      trail (pair (i - 2) (T + 2 - i)) a w +
      trail (pair (i - 1) (T + 2 - i)) a w = w.count (T + 2 - i) := by
  induction h with
  | nil a => simp [ports, trail]
  | @gap a b A L w C hb hr hl ht ih =>
    have hL : L.count (T + 2 - i) = 0 :=
      List.count_eq_zero.mpr (fun hm => by have := hl.1 _ hm; unfold late at this; omega)
    have hin1 : inside (pair (i - 2) (T + 2 - i)) L = 0 :=
      inside_pair_late (by unfold late; omega) hl.1
    have hin2 : inside (pair (i - 1) (T + 2 - i)) L = 0 :=
      inside_pair_late (by unfold late; omega) hl.1
    have hrim1 : rim (pair (i - 2) (T + 2 - i)) a b L = 0 := by
      cases L with
      | nil =>
        simp only [rim, pair]
        unfold room at hr
        split_ifs <;> omega
      | cons x L =>
        have hx := hl.1 x (by simp)
        have hy := hl.1 _ (List.getLast_mem (show x :: L ≠ [] by simp))
        simp only [rim, pair]
        unfold late at hx hy
        split_ifs <;> omega
    have hrim2 : rim (pair (i - 1) (T + 2 - i)) a b L = 0 := by
      cases L with
      | nil =>
        simp only [rim, pair]
        unfold room at hr
        split_ifs <;> omega
      | cons x L =>
        have hx := hl.1 x (by simp)
        have hy := hl.1 _ (List.getLast_mem (show x :: L ≠ [] by simp))
        simp only [rim, pair]
        unfold late at hx hy
        split_ifs <;> omega
    have hih := ih hb
    rw [ports, if_pos hr, List.map_cons, List.count_cons, trail_gap, trail_gap,
      hin1, hin2, hrim1, hrim2, List.count_append, hL, List.count_cons]
    simp only [beq_iff_eq] at hih ⊢
    omega
  | @shut a b A w C hb hr hab ht ih =>
    have hih := ih hb
    have hp : pair (i - 2) (T + 2 - i) a b + pair (i - 1) (T + 2 - i) a b =
        if b = T + 2 - i then 1 else 0 := by
      unfold pair
      unfold room at hr
      unfold late at ha hb
      split_ifs <;> omega
    rw [ports, if_neg hr, trail, trail, List.count_cons]
    simp only [beq_iff_eq] at hih ⊢
    omega

private lemma layout_lead_left_count {T i a : ℕ} {A w : Word} {C : List Word}
    (hi : 2 ≤ i) (hu : 2 * i ≤ T) (ha : ¬ late T i a) (h : Layout T i a A C w) :
    ((ports T i a A).map Prod.fst).count (T + 2 - i) +
      trail (pair (T + 2 - i) (i - 2)) a w +
      trail (pair (T + 2 - i) (i - 1)) a w +
      (if (a :: w).getLast (List.cons_ne_nil a w) = T + 2 - i then 1 else 0) =
      (a :: w).count (T + 2 - i) := by
  induction h with
  | nil a =>
    simp only [ports, List.map_nil, List.count_nil, trail, List.getLast_singleton,
      List.count_cons, beq_iff_eq, zero_add]
  | @gap a b A L w C hb hr hl ht ih =>
    have hL : L.count (T + 2 - i) = 0 :=
      List.count_eq_zero.mpr (fun hm => by have := hl.1 _ hm; unfold late at this; omega)
    have hin1 : inside (pair (T + 2 - i) (i - 2)) L = 0 :=
      inside_pair_late (by unfold late; omega) hl.1
    have hin2 : inside (pair (T + 2 - i) (i - 1)) L = 0 :=
      inside_pair_late (by unfold late; omega) hl.1
    have hrim1 : rim (pair (T + 2 - i) (i - 2)) a b L = 0 := by
      cases L with
      | nil =>
        simp only [rim, pair]
        unfold room at hr
        split_ifs <;> omega
      | cons x L =>
        have hx := hl.1 x (by simp)
        have hy := hl.1 _ (List.getLast_mem (show x :: L ≠ [] by simp))
        simp only [rim, pair]
        unfold late at hx hy
        split_ifs <;> omega
    have hrim2 : rim (pair (T + 2 - i) (i - 1)) a b L = 0 := by
      cases L with
      | nil =>
        simp only [rim, pair]
        unfold room at hr
        split_ifs <;> omega
      | cons x L =>
        have hx := hl.1 x (by simp)
        have hy := hl.1 _ (List.getLast_mem (show x :: L ≠ [] by simp))
        simp only [rim, pair]
        unfold late at hx hy
        split_ifs <;> omega
    have hlast : (a :: (L ++ b :: w)).getLast (List.cons_ne_nil a _) =
        (b :: w).getLast (List.cons_ne_nil b w) := by
      simp [List.cons_append]
    have hih := ih hb
    rw [ports, if_pos hr, List.map_cons, List.count_cons, trail_gap, trail_gap,
      hin1, hin2, hrim1, hrim2, hlast, List.count_cons, List.count_append, hL, zero_add]
    simp only [beq_iff_eq] at hih ⊢
    omega
  | @shut a b A w C hb hr hab ht ih =>
    have hih := ih hb
    have hp : pair (T + 2 - i) (i - 2) a b + pair (T + 2 - i) (i - 1) a b =
        if a = T + 2 - i then 1 else 0 := by
      unfold pair
      unfold room at hr
      unfold late at ha hb
      split_ifs <;> omega
    rw [ports, if_neg hr, trail, trail, List.getLast_cons (List.cons_ne_nil b w), List.count_cons]
    simp only [beq_iff_eq] at hih ⊢
    omega

private lemma lead_row_identities {K t j : ℕ} (hj : 1 ≤ j) (hu : 2 * (j + 1) ≤ K + 2)
    (w : Population K t) :
    let F := leadFlags (j + 1) w
    Flags.size F.a =
      (((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).map Prod.fst).count (K + 3 - j) : ℝ) ∧
    Flags.size F.b =
      (((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).map Prod.snd).count (K + 3 - j) : ℝ) ∧
    ((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).map Prod.fst).count (K + 3 - j) +
      edges (K + 3 - j) (j - 1) w.val + edges (K + 3 - j) j w.val = w.val.count (K + 3 - j) ∧
    ((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).map Prod.snd).count (K + 3 - j) +
      edges (j - 1) (K + 3 - j) w.val + edges j (K + 3 - j) w.val = w.val.count (K + 3 - j) := by
  intro F
  have hq : K + 3 + 1 - (j + 1) = K + 3 - j := by omega
  have hq' : K + 2 + 2 - (j + 1) = K + 3 - j := by omega
  have hj1 : j + 1 - 1 = j := by omega
  have hj2 : j + 1 - 2 = j - 1 := by omega
  have ha : Flags.size F.a =
      (((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).map Prod.fst).count (K + 3 - j) : ℝ) := by
    unfold Flags.size F leadFlags flags
    dsimp only
    have h1 := Fintype.sum_equiv (finCongr (ports_length (spec (j + 1) w)).symm)
      (fun x => (bit (decide (((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).get
        (Fin.cast (ports_length (spec (j + 1) w)).symm x)).1 = K + 3 + 1 - (j + 1))) : ℝ))
      (fun x => (bit (decide (((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).get x).1 =
        K + 3 + 1 - (j + 1))) : ℝ)) (fun _ => rfl)
    refine h1.trans ?_
    rw [sum_bit_eq_count Prod.fst (K + 3 + 1 - (j + 1))
      (ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)), hq]
  have hb : Flags.size F.b =
      (((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).map Prod.snd).count (K + 3 - j) : ℝ) := by
    unfold Flags.size F leadFlags flags
    dsimp only
    have h1 := Fintype.sum_equiv (finCongr (ports_length (spec (j + 1) w)).symm)
      (fun x => (bit (decide (((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).get
        (Fin.cast (ports_length (spec (j + 1) w)).symm x)).2 = K + 3 + 1 - (j + 1))) : ℝ))
      (fun x => (bit (decide (((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).get x).2 =
        K + 3 + 1 - (j + 1))) : ℝ)) (fun _ => rfl)
    refine h1.trans ?_
    rw [sum_bit_eq_count Prod.snd (K + 3 + 1 - (j + 1))
      (ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)), hq]
  have hleft := layout_lead_left_count (by omega : 2 ≤ j + 1) hu
    (by unfold late; omega) (spec (j + 1) w)
  have hright := layout_lead_right_count (by omega : 2 ≤ j + 1) hu
    (by unfold late; omega) (spec (j + 1) w)
  rw [hq', hj1, hj2] at hleft hright
  have hlast : ((K + 4) :: (w.val ++ [K + 4])).getLast (List.cons_ne_nil _ _) = K + 4 := by
    simp [List.cons_append]
  rw [hlast, if_neg (by omega : K + 4 ≠ K + 3 - j), add_zero] at hleft
  rw [pair_count (T := K + 2) (by omega) (by omega),
    pair_count (T := K + 2) (by omega) (by omega)] at hleft
  rw [pair_count (T := K + 2) (by omega) (by omega),
    pair_count (T := K + 2) (by omega) (by omega)] at hright
  have hpad : (w.val ++ [K + 4]).count (K + 3 - j) = w.val.count (K + 3 - j) := by
    simp [List.count_append, List.count_singleton, beq_iff_eq, show K + 4 ≠ K + 3 - j by omega]
  have hpad' : ((K + 4) :: (w.val ++ [K + 4])).count (K + 3 - j) = w.val.count (K + 3 - j) := by
    rw [List.count_cons, hpad]
    simp [beq_iff_eq, show K + 4 ≠ K + 3 - j by omega]
  rw [hpad'] at hleft
  rw [hpad] at hright
  exact ⟨ha, hb, hleft, hright⟩

lemma lead_row_upper {K t j : ℕ} (hj : 1 ≤ j) (hu : 2 * (j + 1) ≤ K + 2) (ht : t ≤ K)
    (w : Population K t) :
    let F := leadFlags (j + 1) w
    Flags.size F.a ≤ ((K + 1 - j : ℕ) : ℝ) + 1 ∧
    Flags.size F.b ≤ ((K + 1 - j : ℕ) : ℝ) + 1 := by
  intro F
  obtain ⟨ha, hb, hleft, hright⟩ := lead_row_identities hj hu w
  have hp : w.val.Perm (gaps K t) :=
    ((mem_validWords_iff _ (sorted K t) _).mp (valid w)).1
  have hcnt : w.val.count (K + 3 - j) ≤ (K + 1 - j) + 1 := by
    rw [hp.count_eq]
    by_cases hj1 : j = 1
    · subst hj1
      have htop : (gaps K t).count (K + 2) = t := by
        simp [gaps, greedyList_count, greedyCount]
      have : K + 3 - 1 = K + 2 := by omega
      rw [this, htop]
      omega
    · rw [show K + 3 - j = (K + 2 - j) + 1 by omega,
        stock_count t (by omega : K + 2 - j ≤ K)]
      omega
  rw [ha, hb]
  refine ⟨?_, ?_⟩
  · exact_mod_cast (show ((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).map Prod.fst).count
      (K + 3 - j) ≤ (K + 1 - j) + 1 by omega)
  · exact_mod_cast (show ((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).map Prod.snd).count
      (K + 3 - j) ≤ (K + 1 - j) + 1 by omega)

lemma lead_row_lower {K t j : ℕ} (hj : 2 ≤ j) (hu : 2 * (j + 1) ≤ K + 2)
    (w : Population K t) :
    let F := leadFlags (j + 1) w
    2 * ((K + 1 - j : ℕ) : ℝ) ≤ Flags.size F.a + Flags.size F.b +
      2 * (hits (K + 2) (j - 1) w.val : ℝ) + 2 * (boundary (K + 2) j w.val : ℝ) := by
  intro F
  obtain ⟨ha, hb, hleft, hright⟩ := lead_row_identities (by omega) hu w
  have hp : w.val.Perm (gaps K t) :=
    ((mem_validWords_iff _ (sorted K t) _).mp (valid w)).1
  have hcnt : w.val.count (K + 3 - j) = (K + 1 - j) + 1 := by
    rw [hp.count_eq, show K + 3 - j = (K + 2 - j) + 1 by omega,
      stock_count t (by omega : K + 2 - j ≤ K)]
    omega
  rw [hcnt] at hleft hright
  have hhits : hits (K + 2) (j - 1) w.val =
      edges (j - 1) (K + 3 - j) w.val + edges (K + 3 - j) (j - 1) w.val := by
    unfold hits
    rw [if_neg (by omega), show K + 2 - (j - 1) = K + 3 - j by omega]
  have hbd : boundary (K + 2) j w.val =
      edges j (K + 3 - j) w.val + edges (K + 3 - j) j w.val := by
    unfold boundary
    rw [show K + 2 + 1 - j = K + 3 - j by omega]
  rw [ha, hb]
  exact_mod_cast (show 2 * (K + 1 - j) ≤
    ((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).map Prod.fst).count (K + 3 - j) +
    ((ports (K + 2) (j + 1) (K + 4) (anchors (j + 1) w)).map Prod.snd).count (K + 3 - j) +
    2 * hits (K + 2) (j - 1) w.val + 2 * boundary (K + 2) j w.val by omega)

lemma lead_row_size {K t j : ℕ} (hj : 1 ≤ j) (hu : 2 * (j + 1) ≤ K + 2) (ht : t ≤ K)
    (w : Population K t) :
    let F := leadFlags (j + 1) w
    Flags.size F.a ≤ ((K + 1 - j : ℕ) : ℝ) + 1 ∧
    Flags.size F.b ≤ ((K + 1 - j : ℕ) : ℝ) + 1 ∧
    (2 ≤ j → 2 * ((K + 1 - j : ℕ) : ℝ) ≤ Flags.size F.a + Flags.size F.b +
      2 * (hits (K + 2) (j - 1) w.val : ℝ) + 2 * (boundary (K + 2) j w.val : ℝ)) := by
  have ⟨h1, h2⟩ := lead_row_upper hj hu ht w
  exact ⟨h1, h2, fun hj2 => lead_row_lower hj2 hu w⟩

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.lead_row_upper
#print axioms SlotMatch.Cut.lead_row_lower
#print axioms SlotMatch.Cut.lead_row_size
