import Mathlib.Tactic
import Diameter.Rejection.SlotCount

namespace ComplementPairs
open Adjacency
def pairs (T i : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a::b::r => (if a=i ∧ a+b=T then 1 else 0) + pairs T i (b::r)

def score (T i : ℕ) (l : List Item) := pairs T i (l.map Prod.fst)

def target (T : ℕ) (x : Item) : List Item → ℕ
  | [] => 0
  | y::_ => if x.1+y.1=T then 1 else 0

variable {T i : ℕ} {x : Item}

lemma insert_score (hi : 2*i<T) (s r : List Item)
    (ha : AdjOkItem T (s++x::r))
    (hr : ∀ y ∈ s, x.1+y.1 ≥ T ↔ 2*y.1 ≥ T) :
    score T i (s++x::r) = score T i (s++r) + if x.1=i then target T x r else 0 := by
  induction s with
  | nil =>
    cases r with
    | nil => simp [score,pairs,target]
    | cons y r =>
      simp only [score,List.nil_append,List.map_cons,pairs,target]
      split_ifs <;> omega
  | cons a s ih =>
    have ht : AdjOkItem T (s++x::r) := by
      cases s with
      | nil => exact ha.2
      | cons => exact ha.2
    specialize ih ht (fun y hy => hr y (by simp [hy]))
    cases s with
    | nil =>
      have hx : T ≤ a.1+x.1 := ha.1
      have he : 2*a.1 ≥ T := (hr a (by simp)).mp (by omega)
      cases r <;> simp only [score,List.cons_append,List.nil_append,List.map_cons,
        List.map_nil,pairs,show a.1 ≠ i by omega,false_and,↓reduceIte] at ih ⊢ <;> omega
    | cons b s =>
      simp only [score,List.cons_append,List.map_cons,pairs] at ih ⊢
      omega

lemma insert_ok (s : List Item) (a y : Item) (r : List Item)
    (ha : AdjOkItem T (s++a::y::r)) (ht : x.1+y.1=T)
    (hr : x.1+a.1 ≥ T ↔ 2*a.1 ≥ T) :
    AdjOkItem T (s++a::x::y::r) ↔ 2*a.1 ≥ T := by
  refine ⟨?_,fun hh => Sharpness.insert_adj s r ha (hr.mpr hh) ht⟩
  clear ha
  induction s with
  | nil =>
    intro h
    have h1 : T ≤ a.1+x.1 := h.1
    exact hr.mp (by omega)
  | cons b s ih =>
    intro h
    cases s with
    | nil => exact ih h.2
    | cons => exact ih h.2

def hit (T : ℕ) (x : Item) (l p : List Item) : Bool :=
  decide (score T x.1 l < score T x.1 p)

lemma hit_iff (hx : 2*x.1<T) (s r : List Item)
    (hr : ∀ y ∈ s, x.1+y.1 ≥ T ↔ 2*y.1 ≥ T) :
    (adjOkItemB T (s++x::r) && hit T x (s++r) (s++x::r)) = true ↔
      AdjOkItem T (s++x::r) ∧ target T x r = 1 := by
  rw [Bool.and_eq_true,adjOkItemB_eq_true_iff]
  apply and_congr_right
  intro h
  rw [hit,decide_eq_true_eq,insert_score hx s r h hr,if_pos rfl]
  cases r <;> simp [target]
  split <;> simp_all

end ComplementPairs
#print axioms ComplementPairs.insert_score
#print axioms ComplementPairs.hit_iff
