import Counting.Complements.BandRows

namespace Pieces
open ComplementPairs.Stage Adjacency Finset
variable {T c j k : ℕ} {u v : List ℕ}

def cross (p : ℕ → ℕ → Prop) (u v : List ℕ) :=
  ∀ x y, u.getLast? = some x → v.head? = some y → p x y

def color (T c a : ℕ) := decide (stage T a < c)

lemma adj_join (T : ℕ) (u v : List ℕ) :
    AdjOk T (u++v) ↔ AdjOk T u ∧ AdjOk T v ∧ cross (fun x y => T ≤ x+y) u v := by
  match u with
  | [] => simp [cross,AdjOk]
  | [a] =>
    cases v <;> simp [cross,AdjOk,ge_iff_le,and_comm]
  | a::b::l =>
    have h := adj_join T (b::l) v
    simp only [List.cons_append,cross,AdjOk,List.getLast?_cons_cons,and_assoc] at *
    rw [h]

lemma edges_join (a b : ℕ) (u v : List ℕ) :
    edges a b (u++v) = edges a b u + edges a b v +
      if u.getLast? = some a ∧ v.head? = some b then 1 else 0 := by
  match u with
  | [] => simp [edges]
  | [x] => cases v <;> simp [edges,add_comm]
  | x::y::l =>
    have h := edges_join a b (y::l) v
    simp only [List.cons_append,edges,List.getLast?_cons_cons] at *
    omega

lemma tri_color {x y z : ℕ} (hk : k < c) (hxy : T ≤ x+y)
    (hyz : T ≤ y+z) (he : x+y+z=T+k) :
    color T c x = true ∧ color T c y = true ∧ color T c z = true := by
  simp only [color,stage,decide_eq_true_eq]
  omega

lemma tri_boundary (u v : List ℕ) (hk : k < c) (ha : AdjOk T (u++v))
    (hc : cross (fun x y => ¬ (color T c x = true ∧ color T c y = true)) u v) :
    triples (T+k) (u++v) = triples (T+k) u + triples (T+k) v := by
  match u with
  | [] => simp [triples]
  | [x] =>
    match v with
    | [] | [_] => simp [triples]
    | y::z::l =>
      have hn : x+y+z ≠ T+k := by
        intro h
        have ht := tri_color hk ha.1 ha.2.1 h
        exact hc x y rfl rfl ⟨ht.1,ht.2.1⟩
      simp [triples,hn]
  | [x,y] =>
    match v with
    | [] => simp [triples]
    | z::l =>
      have hn : x+y+z ≠ T+k := by
        intro h
        have ht := tri_color hk ha.1 ha.2.1 h
        exact hc y z rfl rfl ht.2
      have ih := tri_boundary [y] (z::l) hk ha.2 (by simpa [cross] using hc)
      simpa [triples,hn] using ih
  | x::y::z::l =>
    have ih := tri_boundary (y::z::l) v hk ha.2 (by simpa [cross,List.getLast?_cons_cons] using hc)
    simp only [List.cons_append,triples] at ih ⊢
    omega

lemma tri_join (u v : List ℕ) (hk : k < c) (ha : AdjOk T (u++v))
    (hc : cross (fun x y => color T c x ≠ color T c y) u v) :
    triples (T+k) (u++v) = triples (T+k) u + triples (T+k) v :=
  tri_boundary u v hk ha (fun x y hx hy h => hc x y hx hy (h.1.trans h.2.symm))

def bond (T j k : ℕ) (a b : Option ℕ) :=
  ∑ x ∈ Ico 1 (T+k), if rowIndex T x (T+k-x) = j then
    (if a = some x ∧ b = some (T+k-x) then 1 else 0) else 0

lemma row_boundary (hk : k < c) (ha : AdjOk T (u++v))
    (hc : cross (fun x y => ¬ (color T c x = true ∧ color T c y = true)) u v) (j : ℕ) :
    row T (u++v) j k = row T u j k + row T v j k +
      bond T j k u.getLast? v.head? := by
  simp only [row,bond,tri_boundary u v hk ha hc,edges_join,ite_add_zero,
    ← ite_add_ite,Finset.sum_add_distrib]
  split <;> omega

lemma row_join (hk : k < c) (ha : AdjOk T (u++v))
    (hc : cross (fun x y => color T c x ≠ color T c y) u v) (j : ℕ) :
    row T (u++v) j k = row T u j k + row T v j k +
      bond T j k u.getLast? v.head? :=
  row_boundary hk ha (fun x y hx hy h => hc x y hx hy (h.1.trans h.2.symm)) j

end Pieces
#print axioms Pieces.adj_join
#print axioms Pieces.row_boundary
#print axioms Pieces.row_join
