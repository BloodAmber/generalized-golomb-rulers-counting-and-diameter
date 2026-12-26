import Counting.Complements.MatchLayout

namespace SlotMatch.Cut

open Adjacency

private lemma chunks {T i a : ℕ} {A w : Word} {C : List Word}
    (h : Layout T i a A C w) : ∀ L ∈ C, chunk T i L := by
  induction h with
  | nil _ => simp
  | gap _ _ hl _ ih =>
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · exact hl
    · exact ih M hM
  | shut _ _ _ _ ih => exact ih

private lemma rebuild_aux {T i a : ℕ} {A w : Word} {C D : List Word}
    (h : Layout T i a A C w) (hlen : D.length = C.length)
    (hd : ∀ L ∈ D, chunk T i L) : ∃ v, Layout T i a A D v := by
  induction h generalizing D with
  | nil a =>
    cases D with
    | nil => exact ⟨[], .nil a⟩
    | cons _ _ => simp at hlen
  | gap hb hr _ ht ih =>
    cases D with
    | nil => simp at hlen
    | cons M D =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hM : chunk T i M := hd M (by simp)
      have hD : ∀ L ∈ D, chunk T i L := fun L hL => hd L (by simp [hL])
      obtain ⟨v, hv⟩ := ih hlen hD
      exact ⟨M ++ _ :: v, .gap hb hr hM hv⟩
  | shut hb hr hab ht ih =>
    obtain ⟨v, hv⟩ := ih hlen hd
    exact ⟨_ :: v, .shut hb hr hab hv⟩

lemma rebuild {T i a : ℕ} {A w : Word} {C D : List Word}
    (h : Layout T i a A C w) (p : D.Perm C) : ∃ v, Layout T i a A D v :=
  rebuild_aux h p.length_eq (fun L hL => chunks h L (p.mem_iff.mp hL))

private lemma adjOk_append {T i b : ℕ} {L v : Word}
    (hb : T < b + i) (hl : chunk T i L) (hv : AdjOk T (b :: v)) :
    AdjOk T (L ++ b :: v) := by
  induction L with
  | nil => exact hv
  | cons x L ih =>
    have hx : late T i x := hl.1 x (by simp)
    cases L with
    | nil =>
      unfold late at hx
      exact ⟨by omega, hv⟩
    | cons y L =>
      have hl' : chunk T i (y :: L) := ⟨fun z hz => hl.1 z (by simp [hz]), hl.2.2⟩
      exact ⟨hl.2.1, ih hl'⟩

private lemma layout_adjOk {T i a : ℕ} {A v : Word} {D : List Word}
    (hi : 2 * i ≤ T) (g : Layout T i a A D v) : AdjOk T (a :: v) := by
  induction g with
  | nil _ => simp [AdjOk]
  | @gap a b A L w C _ hr hl _ ih =>
    cases L with
    | nil =>
      unfold room at hr
      exact ⟨by omega, ih⟩
    | cons x L =>
      have hx : late T i x := hl.1 x (by simp)
      have hax : T ≤ a + x := by unfold room late at *; omega
      exact ⟨hax, adjOk_append hr.2 hl ih⟩
  | shut _ _ hab _ ih => exact ⟨hab, ih⟩

private lemma perm_flatten {T i a : ℕ} {A w : Word} {C : List Word}
    (h : Layout T i a A C w) : w.Perm (A ++ C.flatten) := by
  induction h with
  | nil _ => simp
  | @gap a b A L w C _ _ _ _ ih =>
    have h1 : (L ++ b :: w).Perm (L ++ b :: (A ++ C.flatten)) :=
      (ih.cons b).append_left L
    have h2 : (L ++ b :: (A ++ C.flatten)).Perm (b :: (A ++ C.flatten) ++ L) :=
      List.perm_append_comm
    have h3 : (b :: (A ++ C.flatten) ++ L).Perm (b :: A ++ (L ++ C.flatten)) := by
      simp only [List.cons_append, List.append_assoc]
      exact ((List.perm_append_comm).append_left A).cons b
    exact h1.trans (h2.trans h3)
  | shut _ _ _ _ ih => exact ih.cons _

private lemma perm_list_flatten {C D : List Word} (p : D.Perm C) :
    D.flatten.Perm C.flatten := by
  induction p with
  | nil => exact .refl _
  | cons L _ ih => exact ih.append_left L
  | swap L M C =>
    simp only [List.flatten_cons, ← List.append_assoc]
    exact List.perm_append_comm.append_right C.flatten
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma assembled {T i a : ℕ} {A w v : Word} {C D : List Word}
    (hi : 2 * i ≤ T) (h : Layout T i a A C w) (g : Layout T i a A D v) (p : D.Perm C) :
    Adjacency.AdjOk T (a :: v) ∧ v.Perm w :=
  ⟨layout_adjOk hi g,
    (perm_flatten g).trans (((perm_list_flatten p).append_left A).trans (perm_flatten h).symm)⟩

private lemma getLast?_cons_eq {b : ℕ} {w A : Word} (ih : w.getLast? = A.getLast?) :
    (b :: w).getLast? = (b :: A).getLast? := by
  cases w with
  | nil =>
    cases A with
    | nil => rfl
    | cons _ _ =>
      rw [eq_comm] at ih
      simp at ih
  | cons x w =>
    cases A with
    | nil => simp at ih
    | cons y A =>
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact ih

private lemma last_eq {T i a : ℕ} {A w : Word} {C : List Word}
    (h : Layout T i a A C w) : w.getLast? = A.getLast? := by
  induction h with
  | nil _ => rfl
  | @gap _ b _ L w _ _ _ _ _ ih =>
    rw [List.getLast?_append_of_ne_nil L (List.cons_ne_nil b w)]
    exact getLast?_cons_eq ih
  | shut _ _ _ _ ih => exact getLast?_cons_eq ih

private lemma exists_append_of_getLast?_eq_some {v : Word} {s : ℕ}
    (h : v.getLast? = some s) : ∃ t : Word, v = t ++ [s] := by
  induction v with
  | nil => simp at h
  | cons x v ih =>
    cases v with
    | nil =>
      simp at h
      exact ⟨[], by simp [h]⟩
    | cons y v =>
      rw [List.getLast?_cons_cons] at h
      obtain ⟨t, ht⟩ := ih h
      exact ⟨x :: t, by simp [ht]⟩

lemma ends {T i a s : ℕ} {A u v : Word} {C D : List Word}
    (h : Layout T i a A C (u ++ [s])) (g : Layout T i a A D v) :
    ∃ t : Word, v = t ++ [s] := by
  have h1 : A.getLast? = some s := by
    have := last_eq h
    simpa [List.getLast?_append_of_ne_nil] using this.symm
  exact exists_append_of_getLast?_eq_some ((last_eq g).trans h1)

end SlotMatch.Cut

#print axioms SlotMatch.Cut.rebuild
#print axioms SlotMatch.Cut.assembled
#print axioms SlotMatch.Cut.ends
