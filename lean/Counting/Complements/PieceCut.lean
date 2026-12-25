import Counting.Complements.PieceBorder

namespace Pieces
open ComplementPairs.Stage Adjacency

variable {T c h j k : ℕ} {x y z : Node h} {u v : List ℕ}

abbrev Ok (T c : ℕ) {h : ℕ} (x y : Node h) :=
  Local (color T c) (top T c h) (bot T c h) x y

lemma change_side (hy : y ≠ none) (hu : Ok T c x y u) :
    side x = (!side y) := by
  obtain _|⟨b,i⟩ := y
  · contradiction
  have he : b = (!side x) := hu.stop.1
  simp [side,he]

lemma late_nonempty (hu : Ok T c x y u) (hx : side x = false) : u ≠ [] := by
  intro he
  rcases hu.empty he with rfl|rfl
  · simp [side] at hx
  · exact Bool.false_ne_true (hx.symm.trans hu.stop)

lemma merge_good (hy : y ≠ none) (hu : Ok T c x y u) (hv : Ok T c y z v)
    (w : List ℕ) (hw : w.head? = v.head?) :
    AdjOk T (u++w) ↔ AdjOk T u ∧ AdjOk T w ∧ trail T c y u ∧ lead T c y v := by
  have he := change_side hy hu
  rw [adj_join]
  have hb := boundary_valid hy (fun a ha => (hu.color a ha).trans he) hv.color
    (fun h => late_nonempty hu (by simp [he,h])) (late_nonempty hv)
  simp only [cross] at hb ⊢
  rw [hw,hb]

lemma late_large (hu : Ok T c x y u) (hx : side x = false) (a : ℕ) (ha : a ∈ u) :
    c ≤ a := by
  have he := (hu.color a ha).trans hx
  simp [color,stage] at he
  omega

lemma border_charge (hk : k ≤ h) (hy : y ≠ none) (hu : Ok T c x y u)
    (hv : Ok T c y z v) (ht : trail T c y u) (hl : lead T c y v) (j : ℕ) :
    bond T j k u.getLast? v.head? = after T c j k y u + before T c j k y v := by
  obtain _|⟨b,i⟩ := y
  · contradiction
  cases b
  · have he : side x = true := change_side hy hu
    have hi : i = bot T c h u := hu.stop.2 he
    rw [hi]
    simp only [after,before,side,Bool.false_eq_true,if_false,zero_add]
    exact (border_sum (j:=j) hk (ht rfl)
      (fun b e => late_large hv rfl b (List.mem_of_mem_head? e))).1
  · have he : side x = false := change_side hy hu
    have hi := hv.start i rfl
    rw [hi]
    simp only [after,before,side,if_true,add_zero]
    exact (border_sum (j:=j) hk (hl hy rfl)
      (fun a e => late_large hu he a (List.mem_of_getLast? e))).2

lemma merge_sum (hk : k ≤ h) (hc : h < c) (hy : y ≠ none) (hu : Ok T c x y u)
    (hv : Ok T c y z v) (w : List ℕ) (hw : w.head? = v.head?)
    (ha : AdjOk T (u++w)) (j : ℕ) :
    row T (u++w) j k + before T c j k x (u++w) =
      charge T c j k ((x,y),u) + (row T w j k + before T c j k y w) := by
  obtain ⟨_,_,ht,hl⟩ := (merge_good hy hu hv w hw).mp ha
  have hd : cross (fun a b => color T c a ≠ color T c b) u w := by
    intro a b ea eb
    rw [hw] at eb
    rw [hu.color _ (List.mem_of_getLast? ea),hv.color _ (List.mem_of_mem_head? eb),
      change_side hy hu]
    cases side y <;> decide
  have hb : before T c j k x (u++w) = before T c j k x u := by
    unfold before
    split
    · rfl
    next hx =>
      have := late_nonempty hu (by simpa using hx)
      cases u <;> simp_all only [List.cons_append,List.head?_cons,ne_eq,not_true_eq_false]
  rw [row_join (hk.trans_lt hc) ha hd,hb,hw,border_charge hk hy hu hv ht hl]
  simp only [charge,before,hw]
  omega

end Pieces
#print axioms Pieces.merge_good
#print axioms Pieces.merge_sum
