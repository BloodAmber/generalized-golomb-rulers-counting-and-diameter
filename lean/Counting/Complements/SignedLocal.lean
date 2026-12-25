import Counting.Complements.SignedContract
import Counting.Complements.PieceAppend

namespace SignedCover
open Pieces Adjacency ComplementPairs.Stage

def boundary (p : ℕ → Bool) := cross (fun x y => ¬ (p x = true ∧ p y = true))

def Safe (p : ℕ → Bool) (v : Gaps) : Gaps → List Token → Prop
  | u, [] => boundary p u v
  | u, x::t => expand x ≠ [] ∧ boundary p u (expand x) ∧ Safe p v (expand x) t

variable {p : ℕ → Bool} {u v : Gaps} {t : List Token} {T j k c : ℕ}

lemma Path.safe (h : Path p t) (u v : Gaps) : Safe p v u t := by
  induction h generalizing u with
  | last x hx =>
    simp [Safe,expand,boundary,cross,hx]
    rintro _ _ rfl _ h
    simp [hx] at h
  | @step x a l hx _ _ ih =>
    cases a with
    | nil => simpa [Safe,gap,expand,boundary,cross,hx] using ih [x]
    | cons y ys =>
      simp only [gap,List.cons_append,List.nil_append,Safe,expand]
      refine ⟨by simp,?_,by simp,?_,ih _⟩ <;> simp [boundary,cross,hx]

def valid (T : ℕ) (v : Gaps) : Gaps → List Token → Prop
  | u, [] => AdjOk T u ∧ AdjOk T v ∧ cross (fun x y => T ≤ x+y) u v
  | u, x::t => AdjOk T u ∧ valid T v (expand x) t ∧
      cross (fun x y => T ≤ x+y) u (expand x)

def localRow (T j k : ℕ) (v : Gaps) : Gaps → List Token → ℕ
  | u, [] => row T u j k + row T v j k + bond T j k u.getLast? v.head?
  | u, x::t => row T u j k + localRow T j k v (expand x) t +
      bond T j k u.getLast? (expand x).head?

lemma front {x : Gaps} (hx : x ≠ []) (t : List Token) (v : Gaps) :
    (unpack (x,t,v)).head? = x.head? := by
  cases x <;> simp_all [unpack]

theorem local_valid (h : Safe p v u t) :
    AdjOk T (unpack (u,t,v)) ↔ valid T v u t := by
  induction t generalizing u with
  | nil => exact adj_join _ _ _
  | cons x t ih =>
    rw [Safe] at h
    have he : unpack (u,x::t,v) = u ++ unpack (expand x,t,v) := by simp [unpack]
    rw [he,adj_join,ih h.2.2,valid]
    simp only [cross,front h.1]

theorem local_row (h : Safe (color T c) v u t) (hk : k < c)
    (ha : AdjOk T (unpack (u,t,v))) :
    row T (unpack (u,t,v)) j k = localRow T j k v u t := by
  induction t generalizing u with
  | nil => exact row_boundary hk ha h _
  | cons x t ih =>
    rw [Safe] at h
    have he : unpack (u,x::t,v) = u ++ unpack (expand x,t,v) := by simp [unpack]
    rw [he] at ha ⊢
    have hb : boundary (color T c) u (unpack (expand x,t,v)) := by
      simpa only [boundary,cross,front h.1] using h.2.1
    rw [row_boundary hk ha hb,front h.1,ih h.2.2 ((adj_join _ _ _).mp ha).2.1,localRow]

end SignedCover
#print axioms SignedCover.local_valid
#print axioms SignedCover.local_row
