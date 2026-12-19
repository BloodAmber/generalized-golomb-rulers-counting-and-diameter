import Foundations.Adjacency
import Foundations.Greedy

/-!
  Low-element hit counting for `2 * a < T ∧ a + b = T`:
  upper bound by contiguous segment sums, monotonicity under valid insertion,
  and strict +1 gain when inserting a low element immediately before its
  complement.

  Pure Lean 4 (Init/Std only), no `sorry`, no `axiom`, no `native_decide`.
-/

namespace Sharpness

/-- Count adjacent pairs `(a, b)` in `w` satisfying `2 * a < T ∧ a + b = T`. -/
def hits (T : Nat) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if 2 * a < T ∧ a + b = T then 1 else 0) + hits T (b :: rest)

theorem hits_le (T : Nat) : ∀ w : List Nat, hits T w ≤ (Greedy.segSums w).count T
  | [] => by simp [hits, Greedy.segSums]
  | [_] => by simp [hits]
  | a :: b :: rest => by
    have ih := hits_le T (b :: rest)
    rw [hits, Greedy.segSums, List.count_append]
    simp only [Greedy.prefixSums, List.map_cons, List.count_cons]
    by_cases h : 2 * a < T ∧ a + b = T
    · simp only [h, and_self, beq_self_eq_true, ↓reduceIte]
      omega
    · simp only [h, ↓reduceIte]
      omega

private theorem hits_insert_ge {T : Nat} {x : Adjacency.Item} :
    ∀ (l₁ l₂ : List Adjacency.Item),
      Adjacency.AdjOkItem T (l₁ ++ x :: l₂) →
      (∀ y ∈ l₁, x.1 + y.1 ≥ T ↔ 2 * y.1 ≥ T) →
      hits T ((l₁ ++ l₂).map Prod.fst) +
        (match l₂ with
         | [] => 0
         | y :: _ => if 2 * x.1 < T ∧ x.1 + y.1 = T then 1 else 0)
      ≤ hits T ((l₁ ++ x :: l₂).map Prod.fst)
  | [], [], _, _ => by simp [hits]
  | [], y :: r, _, _ => by
    simp only [List.nil_append, List.map_cons, hits]
    omega
  | [a], [], _, _ => by
    simp only [List.singleton_append, List.append_nil, List.map_cons, List.map_nil, hits]
    omega
  | [a], y :: r, hAdj, hrel => by
    have hax : a.1 + x.1 ≥ T := hAdj.1
    have ha2 : 2 * a.1 ≥ T := (hrel a (by simp)).mp (by omega)
    have hnot : ¬ (2 * a.1 < T ∧ a.1 + y.1 = T) := by omega
    simp only [List.singleton_append, List.map_cons, hits, hnot, ↓reduceIte]
    omega
  | a :: b :: rest, l₂, hAdj, hrel => by
    have hAdj' : Adjacency.AdjOkItem T ((b :: rest) ++ x :: l₂) := hAdj.2
    have hrel' : ∀ y ∈ b :: rest, x.1 + y.1 ≥ T ↔ 2 * y.1 ≥ T :=
      fun y hy => hrel y (by simp [hy])
    have ih := hits_insert_ge (b :: rest) l₂ hAdj' hrel'
    simp only [List.cons_append, List.map_cons, hits] at ih ⊢
    omega

theorem hits_mono {T : Nat} {x : Adjacency.Item} {l p : List Adjacency.Item}
    (hrel : ∀ y ∈ l, x.1 + y.1 ≥ T ↔ 2 * y.1 ≥ T)
    (hp : p ∈ Adjacency.validInsertions T x l) :
    hits T (l.map Prod.fst) ≤ hits T (p.map Prod.fst) := by
  rw [Adjacency.mem_validInsertions_iff, Adjacency.mem_insertAll_iff] at hp
  rcases hp with ⟨⟨l₁, l₂, rfl, rfl⟩, hAdj⟩
  have h := hits_insert_ge l₁ l₂ hAdj (fun y hy => hrel y (by simp [hy]))
  omega

theorem hits_extra {T : Nat} {x y : Adjacency.Item} (l r : List Adjacency.Item)
    (hx : 2 * x.1 < T) (he : x.1 + y.1 = T)
    (hp : l ++ x :: y :: r ∈ Adjacency.validInsertions T x (l ++ y :: r))
    (hrel : ∀ z ∈ l ++ y :: r, x.1 + z.1 ≥ T ↔ 2 * z.1 ≥ T) :
    hits T ((l ++ y :: r).map Prod.fst) + 1 ≤ hits T ((l ++ x :: y :: r).map Prod.fst) := by
  have hAdj : Adjacency.AdjOkItem T (l ++ x :: y :: r) :=
    ((Adjacency.mem_validInsertions_iff T x (l ++ y :: r) (l ++ x :: y :: r)).mp hp).2
  have h := hits_insert_ge l (y :: r) hAdj (fun z hz => hrel z (by simp [hz]))
  simp only [hx, he, and_self, ↓reduceIte] at h
  exact h

end Sharpness

#print axioms Sharpness.hits_le
#print axioms Sharpness.hits_mono
#print axioms Sharpness.hits_extra
