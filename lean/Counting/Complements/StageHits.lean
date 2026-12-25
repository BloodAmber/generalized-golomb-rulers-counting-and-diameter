import Counting.Complements.ComplementLaw

namespace ComplementPairs.Stage
open Adjacency

def edges (u v : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a::b::l => (if a=u ∧ b=v then 1 else 0) + edges u v (b::l)

private lemma getLast?_cons_getD (a L : ℕ) (s : List ℕ) :
    (a :: s).getLast?.getD L = s.getLast?.getD a := by
  induction s generalizing a L with
  | nil => rfl
  | cons c s' ih =>
    rw [List.getLast?_cons_cons, ih c L, ih c a]

theorem insert_edges (u v L R x : ℕ) (s t : List ℕ) :
    edges u v (L :: (s ++ x :: t) ++ [R]) + (if (s.getLast?.getD L)=u ∧ (t.head?.getD R)=v then 1 else 0) =
    edges u v (L :: (s ++ t) ++ [R]) + (if (s.getLast?.getD L)=u ∧ x=v then 1 else 0) + (if x=u ∧ (t.head?.getD R)=v then 1 else 0) := by
  induction s generalizing L with
  | nil =>
    cases t with
    | nil =>
      simp only [List.nil_append, List.getLast?_nil, List.head?_nil, Option.getD_none,
        List.cons_append, edges]
      omega
    | cons b t' =>
      simp only [List.nil_append, List.getLast?_nil, List.head?_cons, Option.getD_none,
        Option.getD_some, List.cons_append, edges]
      omega
  | cons a s' ih =>
    rw [getLast?_cons_getD]
    have h := ih a
    simp only [List.cons_append, edges] at h ⊢
    omega

private lemma edges_append_zero (u v : ℕ) (l : List ℕ) (hv : v ≠ 0) :
    edges u v (l ++ [0]) = edges u v l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [edges, hv.symm]
    | cons b t' =>
      simp only [List.cons_append, edges] at ih ⊢
      rw [ih]

theorem strip (u v : ℕ) (l : List ℕ) (hu : u ≠ 0) (hv : v ≠ 0) :
    edges u v (0 :: l ++ [0]) = edges u v l := by
  cases l with
  | nil => simp [edges, hu.symm]
  | cons a t =>
    have h := edges_append_zero u v (a :: t) hv
    simp only [List.cons_append, edges, hu.symm, false_and, ↓reduceIte, zero_add]
    simpa [List.cons_append] using h

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.insert_edges
#print axioms ComplementPairs.Stage.strip
