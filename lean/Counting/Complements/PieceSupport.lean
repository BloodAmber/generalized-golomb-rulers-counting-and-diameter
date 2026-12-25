import Counting.Complements.PieceTotal

namespace Pieces
open ComplementPairs.Stage Adjacency Finset

variable {T c h j k : ℕ} {u : List ℕ}

lemma edge_mem (u : List ℕ) {a b : ℕ} (hne : edges a b u ≠ 0) : a ∈ u ∧ b ∈ u := by
  match u with
  | [] | [_] => simp [edges] at hne
  | x::y::l =>
    by_cases he : x=a ∧ y=b
    · simp [he.1,he.2]
    rw [edges,if_neg he,zero_add] at hne
    exact ⟨List.mem_cons_of_mem _ (edge_mem (y::l) hne).1,
      List.mem_cons_of_mem _ (edge_mem (y::l) hne).2⟩

lemma only_top (hc : 2*c ≤ T) (hk : k < c) (hj : c ≤ j) (hn : j ≠ T/2)
    (he : ∀ a ∈ u, color T c a = true) : row T u j k = 0 := by
  rw [row,if_neg (by omega : j ≠ k),zero_add]
  apply sum_eq_zero
  intro a _
  split
  next hr =>
    by_contra h
    obtain ⟨ha,hb⟩ := edge_mem _ h
    have hx := he _ ha
    have hy := he _ hb
    simp [color,stage] at hx hy
    unfold rowIndex at hr
    omega
  rfl

lemma only_late (hc : 2*c ≤ T) (hk : k < c) (hj : j < c)
    (hadj : AdjOk T u) (he : ∀ a ∈ u, color T c a = false) : row T u j k = 0 := by
  have hz : early T c u = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨hm,hp⟩ := List.mem_filter.mp ha
    exact Bool.false_ne_true ((he a hm).symm.trans hp)
  rw [← row_early (by omega : c ≤ T/2) hj (by omega : 2*k<T) hadj,hz]
  simp [row,triples,edges]

lemma bond_high (hc : 2*c ≤ T) (hj : j < c) {a b : Option ℕ}
    (ha : ∀ x, a = some x → c ≤ x) (hb : ∀ y, b = some y → c ≤ y) :
    bond T j k a b = 0 := by
  apply sum_eq_zero
  intro i _
  split
  next hr =>
    apply if_neg
    rintro ⟨hx,hy⟩
    have := ha _ hx
    have := hb _ hy
    unfold rowIndex at hr
    omega
  rfl

lemma decoded_high (hc : 2*c ≤ T) (x : Node h) (a : ℕ) (he : decode T c x = some a) :
    c ≤ a := by
  obtain _|⟨b,i⟩ := x
  · contradiction
  unfold decode at he
  split at he <;> simp at he
  omega

theorem charge_support (hc : 2*c ≤ T) (hk : k < c) {a : Piece h}
    (hg : good T c a) (ha : allowed (color T c) (top T c h) (bot T c h) a) :
    (side a.1.1 = true → c ≤ j → j ≠ T/2 → charge T c j k a = 0) ∧
    (side a.1.1 = false → j < c → charge T c j k a = 0) := by
  rcases a with ⟨⟨x,y⟩,u⟩
  change Ok T c x y u at ha
  dsimp only [charge]
  constructor
  · intro he hj hn
    have hw := only_top hc hk hj hn (he ▸ ha.color : ∀ a ∈ u, color T c a = true)
    by_cases hy : y = none
    · simp [hw,before,after,he,hy,show side (none : Node h) = true from rfl,show decode T c (none : Node h) = none from rfl]
    have ht : side y = false := by
      have hm := change_side hy ha
      cases ho : side y <;> simp_all
    simp [hw,before,after,he,ht]
  · intro he hj
    have hw := only_late hc hk hj hg.1 (he ▸ ha.color : ∀ a ∈ u, color T c a = false)
    have hl := late_large ha he
    have hb := bond_high (k:=k) hc hj (decoded_high hc x)
      (fun a e => hl a (List.mem_of_mem_head? (l:=u) e))
    have hd := bond_high (a:=u.getLast?) (k:=k) hc hj
      (fun a e => hl a (List.mem_of_getLast? e)) (decoded_high hc y)
    simp [hw,before,after,hb,hd]

end Pieces
#print axioms Pieces.charge_support
