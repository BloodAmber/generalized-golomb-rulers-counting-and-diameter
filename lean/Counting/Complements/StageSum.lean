import Counting.Complements.StageHits

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

def walk (g : ℕ → ℕ → ℝ) (a : ℕ) : List ℕ → ℝ
  | [] => g a 0
  | b::l => g a b + walk g b l

lemma insert_sum (x : Item) (l : List Item) (F : List Item → ℝ) (a : ℕ)
    (g : ℕ → ℕ → ℝ)
    (h : ∀ s t : List Item, l = s++t → F (s++x::t) =
      g ((s.map Prod.fst).getLast?.getD a) ((t.map Prod.fst).head?.getD 0)) :
    ((insertAll x l).map F).sum = walk g a (l.map Prod.fst) := by
  induction l generalizing a F with
  | nil => simpa [insertAll,walk] using h [] [] rfl
  | cons b l ih =>
    rw [insertAll,List.map_cons,List.sum_cons,List.map_map,List.map_cons,walk,
      show F (x::b::l) = g a b.1 from h [] (b::l) rfl]
    congr 1
    apply ih
    intro s t he
    have hh := h (b::s) t (by simp [he])
    cases s <;> simpa [Function.comp] using hh

def atom (u v a b : ℕ) : ℝ := if a=u ∧ b=v then 1 else 0

lemma walk_atom (u v a : ℕ) (l : List ℕ) :
    walk (atom u v) a l = (edges u v (a :: l ++ [0]) : ℝ) := by
  induction l generalizing a with
  | nil => simp [walk,edges,atom]
  | cons b l ih => simp only [walk,ih,List.cons_append,edges,Nat.cast_add,atom]; push_cast; rfl

lemma walk_right (b a : ℕ) (hb : 0 < b) (l : List ℕ) :
    walk (fun _ y => if y=b then 1 else 0) a l = (l.count b:ℝ) := by
  induction l generalizing a with
  | nil => simp [walk,hb.ne',Ne.symm hb.ne']
  | cons c l ih =>
    rw [walk,ih,List.count_cons]
    simp only [beq_iff_eq]
    split <;> push_cast <;> ring

lemma walk_left (b a : ℕ) (l : List ℕ) :
    walk (fun y _ => if y=b then 1 else 0) a l =
      (if a=b then 1 else 0) + (l.count b:ℝ) := by
  induction l generalizing a with
  | nil => simp [walk]
  | cons c l ih =>
    rw [walk,ih,List.count_cons]
    simp only [beq_iff_eq]
    split_ifs <;> push_cast <;> ring

def charge (i b : ℕ) (u v z : ℝ) (a c : ℕ) :=
  ((if a=b then 1 else 0)-atom b i a c)*u +
  ((if c=b then 1 else 0)-atom i b a c)*v + atom b b a c*z

lemma charge_sum {i b : ℕ} (hi : 0 < i) (hb : 0 < b) (u v z : ℝ) (l : List ℕ) :
    walk (charge i b u v z) 0 l =
    ((l.count b:ℝ)-edges b i l)*u + ((l.count b:ℝ)-edges i b l)*v + edges b b l*z := by
  have h (a : ℕ) (s : List ℕ) : walk (charge i b u v z) a s =
      (walk (fun y _ => if y=b then 1 else 0) a s - walk (atom b i) a s)*u +
      (walk (fun _ y => if y=b then 1 else 0) a s - walk (atom i b) a s)*v +
      walk (atom b b) a s*z := by
    induction s generalizing a with
    | nil => rfl
    | cons c s ih => simp only [walk,ih,charge]; ring
  rw [h,walk_left,walk_right _ _ hb,walk_atom,walk_atom,walk_atom,
    strip _ _ _ hb.ne' hi.ne',strip _ _ _ hi.ne' hb.ne',strip _ _ _ hb.ne' hb.ne',
    if_neg (Ne.symm hb.ne'),zero_add]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.insert_sum
#print axioms ComplementPairs.Stage.walk_atom
#print axioms ComplementPairs.Stage.walk_right
#print axioms ComplementPairs.Stage.walk_left
#print axioms ComplementPairs.Stage.charge_sum
