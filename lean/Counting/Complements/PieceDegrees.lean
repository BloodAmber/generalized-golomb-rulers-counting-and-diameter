import Counting.Complements.PieceCombine

namespace Pieces
open Orientation Finset
noncomputable section
variable {T c h : ℕ}

def degree (D : Book h) (x : Node h) := ∑ y, table D x y

lemma incoming (l : List (Key (Fin (h+1)))) (x : Node h) :
    ∑ y, l.count (y,x) = (l.map Prod.snd).count x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨b,c⟩
    by_cases he : c=x
    · subst c
      simp [List.count_cons,sum_add_distrib,ih]
    simpa [List.count_cons,he] using ih

lemma dest (x : Node h) (l : List (Node h)) :
    (chain none x l).map Prod.snd = l++[none] := by
  induction l generalizing x with
  | nil => rfl
  | cons a t ih => simp [chain,ih]

lemma book_table (T c h : ℕ) (w : List ℕ) (x y : Node h) :
    table (book T c h w) x y =
      (chain none none (logbook T c h w).1).count (x,y) := by
  unfold table book data logbook
  rw [bucket_length,(spec _ _ _ w).1]

lemma balance (T c h : ℕ) (w : List ℕ) (x : Node h) :
    degree (book T c h w) x = ∑ y, table (book T c h w) y x := by
  simp only [degree,book_table,outgoing,incoming,chain_source,dest]
  simp [List.count_cons,List.count_append,add_comm]

lemma root (T c h : ℕ) (w : List ℕ) : degree (book T c h w) none = 1 := by
  have hn : none ∉ (logbook T c h w).1 := (spec _ _ _ w).2.1
  simp only [degree,book_table,outgoing,chain_source,List.count_cons_self,
    List.count_eq_zero_of_not_mem hn]

lemma bounded (m : List (Piece h)) (f : Key (Fin (h+1)) → Node h)
    (x : Node h) (hf : ∀ a ∈ m, f a.1 = x → a.2 ≠ []) :
    ((m.map Prod.fst).map f).count x ≤ (join m).length := by
  induction m with
  | nil => simp [join]
  | cons a m ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp hf
    specialize ih ht
    simp only [join,List.map_cons,List.flatten_cons,List.length_append,List.count_cons,
      beq_iff_eq] at ih ⊢
    split
    next he =>
      have := List.length_pos_of_ne_nil (ha he)
      omega
    omega

lemma degree_bound (T c h : ℕ) (w : List ℕ) (x : Node h) (hx : x ≠ none) :
    degree (book T c h w) x ≤ w.length := by
  let m := (logbook T c h w).2
  have he : join m = w := (spec _ _ _ w).2.2.2
  have hl : ∀ a ∈ m, allowed (color T c) (top T c h) (bot T c h) a := (spec _ _ _ w).2.2.1
  cases hs : side x with
  | false =>
    unfold degree book data table
    simp only [bucket_length,outgoing]
    refine le_trans ?_ (congrArg List.length he).le
    apply bounded
    intro a ha h
    apply late_nonempty (hl a ha)
    rwa [h]
  | true =>
    rw [balance]
    unfold book data table
    simp only [bucket_length,incoming]
    refine le_trans ?_ (congrArg List.length he).le
    apply bounded
    intro a ha h
    have hy : a.1.2 ≠ none := h.symm ▸ hx
    apply late_nonempty (hl a ha)
    rw [change_side hy (hl a ha),h,hs]
    rfl

end
end Pieces
#print axioms Pieces.degree_bound
#print axioms Pieces.balance
#print axioms Pieces.root
