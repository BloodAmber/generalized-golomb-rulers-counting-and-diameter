import Counting.Complements.StageLaw

namespace ComplementPairs.Stage
open Adjacency

theorem walk_edit (g : ℕ → ℕ → ℝ) (a x : ℕ) (s t : List ℕ) :
    walk g a (s++x::t) + g (s.getLast?.getD a) (t.head?.getD 0) =
      walk g a (s++t) + g (s.getLast?.getD a) x + g x (t.head?.getD 0) := by
  induction s generalizing a with
  | nil =>
    cases t with
    | nil => simp [walk]; ring
    | cons b t => simp [walk]; ring
  | cons b s ih =>
    have hlast : (b :: s).getLast?.getD a = s.getLast?.getD b := by
      cases s with
      | nil => rfl
      | cons c s =>
        rw [List.getLast?_cons_cons]
        cases h : (c :: s).getLast? with
        | none => simp at h
        | some z => rfl
    rw [List.cons_append, List.cons_append, walk, walk, hlast]
    have h := ih b
    linarith

theorem walk_congr (g f : ℕ → ℕ → ℝ) (a : ℕ) (l : List ℕ)
    (h : ∀ x ∈ a::l++[0], ∀ y ∈ a::l++[0], g x y = f x y) :
    walk g a l = walk f a l := by
  induction l generalizing a with
  | nil =>
    exact h a (by simp) 0 (by simp)
  | cons b l ih =>
    simp only [walk]
    rw [h a (by simp) b (by simp),
      ih b (fun x hx y hy => h x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))]

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.walk_edit
#print axioms ComplementPairs.Stage.walk_congr
