import Counting.Complements.PieceCut

namespace Pieces
open ComplementPairs.Stage Adjacency Orientation

variable {T c h j k : ℕ} {x y : Node h} {u : List ℕ} {m : List (Piece h)}
  {z : List (Node h)}

def join (m : List (Piece h)) := (m.map Prod.snd).flatten

lemma next_piece (hy : y ≠ none) (he : m.map Prod.fst = chain none y z)
    (hn : none ∉ z) (hl : ∀ a ∈ m, allowed (color T c) (top T c h) (bot T c h) a) :
    ∃ b v t, m = ((y,b),v)::t ∧ Ok T c y b v ∧ (join m).head? = v.head? := by
  cases m with
  | nil => cases z <;> simp [chain] at he
  | cons a t =>
    rcases a with ⟨e,v⟩
    have ha := hl (e,v) (by simp)
    cases z with
    | nil =>
      simp [chain] at he
      obtain ⟨rfl,rfl⟩ := he
      exact ⟨none,v,[],rfl,ha,by simp [join]⟩
    | cons b z =>
      simp only [List.map_cons,chain,List.cons.injEq] at he
      obtain ⟨rfl,_⟩ := he
      have hb : b ≠ none := fun h => hn (by simp [h])
      have hv : v ≠ [] := fun h => hb ((ha.empty h).resolve_left hy)
      refine ⟨b,v,t,rfl,ha,?_⟩
      cases v <;> simp_all only [join,List.map_cons,List.flatten_cons,
        List.cons_append,List.head?_cons,ne_eq,not_true_eq_false]

lemma path_total (hk : k ≤ h) (hc : h < c) (j : ℕ)
    (he : m.map Prod.fst = chain none x z) (hn : none ∉ z)
    (hl : ∀ a ∈ m, allowed (color T c) (top T c h) (bot T c h) a) :
    ((∀ a ∈ m, good T c a) ↔ AdjOk T (join m) ∧ lead T c x (join m)) ∧
    (AdjOk T (join m) → row T (join m) j k + before T c j k x (join m) =
      (m.map (charge T c j k)).sum) := by
  induction z generalizing x m with
  | nil =>
    match m with
    | [] | _::_::_ => simp [chain] at he
    | [(e,u)] =>
      simp [chain] at he
      subst e
      simp [join,good,trail,side,charge,after,decode]
  | cons y z ih =>
    cases m with
    | nil => simp [chain] at he
    | cons a m =>
      rcases a with ⟨e,u⟩
      simp only [List.map_cons,chain,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      have hy : y ≠ none := fun h => hn (by simp [h])
      have hn' : none ∉ z := fun h => hn (by simp [h])
      obtain ⟨hu,hl⟩ := List.forall_mem_cons.mp hl
      change Ok T c x y u at hu
      obtain ⟨hf,hs⟩ := ih he hn' hl
      obtain ⟨b,v,t,hm,hv,hw⟩ := next_piece hy he hn' hl
      have ha := merge_good hy hu hv _ hw
      have hr : lead T c y (join m) = lead T c y v := by unfold lead; rw [hw]
      have hlead : lead T c x (u++join m) ↔ lead T c x u := by
        by_cases h : u = []
        · have hx := (hu.empty h).resolve_right hy
          simp [hx,lead]
        cases u <;> simp_all only [lead,List.cons_append,List.head?_cons,ne_eq,
          not_true_eq_false,iff_self]
      rw [hr] at hf
      have hj : join (((x,y),u)::m) = u++join m := rfl
      rw [hj]
      constructor
      · rw [List.forall_mem_cons,hf,ha,hlead]
        simp only [good]
        tauto
      · intro h
        rw [merge_sum hk hc hy hu hv _ hw h j,hs (ha.mp h).2.1]
        rfl

theorem word_total (hk : k ≤ h) (hc : h < c) (w : List ℕ) (j : ℕ) :
    let m := (encode (color T c) (top T c h) (bot T c h) w).2
    ((∀ a ∈ m, good T c a) ↔ AdjOk T w) ∧
    (AdjOk T w → row T w j k = (m.map (charge T c j k)).sum) := by
  obtain ⟨he,hn,hl,hf⟩ := spec (color T c) (top T c h) (bot T c h) w
  have r := path_total hk hc j he hn hl
  simpa only [join,hf,lead,before,side,if_true,add_zero,ne_eq,not_true_eq_false,
    false_implies,and_true] using r

end Pieces
#print axioms Pieces.word_total
