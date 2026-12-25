import Counting.Complements.ComplementLaw

namespace ComplementPairs.Stage
open Adjacency

private lemma adjOk_insert_iff {T a : ℕ} :
    ∀ (u v : List ℕ), AdjOk T (u ++ v) →
      (AdjOk T (u ++ a :: v) ↔
        (∀ b, u.getLast? = some b → b + a ≥ T) ∧
        (∀ c, v.head? = some c → a + c ≥ T))
  | [], [], _ => by simp [AdjOk]
  | [], c :: cs, ha => by
    simp only [List.nil_append] at ha
    simp [AdjOk, ha]
  | [b], [], _ => by simp [AdjOk]
  | [b], c :: cs, ha => by
    simp only [List.singleton_append, AdjOk] at ha
    simp [AdjOk, ha.2]
  | b₁ :: b₂ :: bs, v, ha => by
    simp only [List.cons_append, AdjOk] at ha
    have ih := adjOk_insert_iff (a := a) (b₂ :: bs) v ha.2
    simp only [List.cons_append, AdjOk, ha.1, true_and, List.getLast?_cons_cons]
    simpa [List.cons_append] using ih

private lemma adjOk_adjacent {T : ℕ} :
    ∀ (u v : List ℕ), AdjOk T (u ++ v) →
      u.getLast?.getD 0 = 0 ∨ v.head?.getD 0 = 0 ∨
      u.getLast?.getD 0 + v.head?.getD 0 ≥ T
  | [], _, _ => Or.inl rfl
  | [_], [], _ => Or.inr (Or.inl rfl)
  | [_], _ :: _, ha => Or.inr (Or.inr ha.1)
  | _ :: b :: bs, v, ha => by
    have ih := adjOk_adjacent (b :: bs) v ha.2
    simpa [List.getLast?_cons_cons] using ih

theorem legal {T : ℕ} {x : Item} (s t : List Item)
    (ha : AdjOkItem T (s++t))
    (hp : ∀ y ∈ s++t, 0 < y.1)
    (hr : ∀ y ∈ s++t, x.1+y.1 ≥ T ↔ 2*y.1 ≥ T) :
    AdjOkItem T (s++x::t) ↔
      ((s.map Prod.fst).getLast?.getD 0 = 0 ∨ 2*((s.map Prod.fst).getLast?.getD 0) ≥ T) ∧
      ((t.map Prod.fst).head?.getD 0 = 0 ∨ 2*((t.map Prod.fst).head?.getD 0) ≥ T) := by
  have ha' : AdjOk T (s.map Prod.fst ++ t.map Prod.fst) := by
    simpa [AdjOkItem, List.map_append] using ha
  have hiff : AdjOkItem T (s ++ x :: t) ↔
      (∀ b, (s.map Prod.fst).getLast? = some b → b + x.1 ≥ T) ∧
      (∀ c, (t.map Prod.fst).head? = some c → x.1 + c ≥ T) := by
    simpa [AdjOkItem, List.map_append] using adjOk_insert_iff (a := x.1) (s.map Prod.fst) (t.map Prod.fst) ha'
  rw [hiff]
  refine and_congr ?_ ?_
  · cases hs : s.getLast? with
    | none =>
      have hnil : s = [] := List.getLast?_eq_none_iff.mp hs
      subst hnil
      simp
    | some y =>
      have hy : y ∈ s ++ t := List.mem_append_left t (List.mem_of_getLast? hs)
      have hmap : (s.map Prod.fst).getLast? = some y.1 := by
        rw [List.getLast?_map, hs]
        rfl
      have hpos := hp y hy
      have hrel := hr y hy
      simp only [hmap, Option.some.injEq, forall_eq', Option.getD_some]
      constructor
      · intro h
        exact Or.inr (hrel.mp (by omega))
      · rintro (h0 | h2)
        · omega
        · have := hrel.mpr h2; omega
  · cases t with
    | nil => simp
    | cons y ts =>
      have hy : y ∈ s ++ y :: ts := by simp
      have hpos := hp y hy
      have hrel := hr y hy
      simp only [List.map_cons, List.head?_cons, Option.some.injEq, forall_eq', Option.getD_some]
      constructor
      · intro h
        exact Or.inr (hrel.mp h)
      · rintro (h0 | h2)
        · omega
        · exact hrel.mpr h2

theorem adjacent {T : ℕ} (s t : List Item) (ha : AdjOkItem T (s++t)) :
    (s.map Prod.fst).getLast?.getD 0 = 0 ∨
    (t.map Prod.fst).head?.getD 0 = 0 ∨
    (s.map Prod.fst).getLast?.getD 0 + (t.map Prod.fst).head?.getD 0 ≥ T := by
  have ha' : AdjOk T (s.map Prod.fst ++ t.map Prod.fst) := by
    simpa [AdjOkItem, List.map_append] using ha
  exact adjOk_adjacent (s.map Prod.fst) (t.map Prod.fst) ha'

end ComplementPairs.Stage

#print axioms ComplementPairs.Stage.legal
#print axioms ComplementPairs.Stage.adjacent
