import Counting.Complements.SignedGuard

namespace SignedCover
open Adjacency Pieces ComplementPairs.Stage Finset
open scoped Classical

def edgeOk (T : ℕ) (u v : Gaps) (e : Arc) :=
  AdjOk T (e.1.elim u expand) ∧
    cross (fun x y => T ≤ x+y) (e.1.elim u expand) (e.2.elim v expand)

def edgeRow (T j k : ℕ) (u v : Gaps) (e : Arc) :=
  row T (e.1.elim u expand) j k +
    bond T j k (e.1.elim u expand).getLast? (e.2.elim v expand).head?

variable {T h : ℕ}

lemma valid_edges (T : ℕ) (u v : Gaps) (a : Node) (t : List Token) :
    valid T v (a.elim u expand) t ↔
    AdjOk T v ∧ ∀ e ∈ arcs a t, edgeOk T u v e := by
  induction t generalizing a with
  | nil => simp [valid,arcs,links,edgeOk,and_left_comm]
  | cons x t ih =>
    have he : arcs a (x::t) = (a,some x)::arcs (some x) t := rfl
    rw [valid,he,List.forall_mem_cons]
    specialize ih (some x)
    simp only [Option.elim_some] at ih
    rw [ih]
    simp only [edgeOk,Option.elim_some]
    tauto

lemma sum_edges (T j k : ℕ) (u v : Gaps) (a : Node) (t : List Token) :
    localRow T j k v (a.elim u expand) t =
    row T v j k + ((arcs a t).map (edgeRow T j k u v)).sum := by
  induction t generalizing a with
  | nil => simp [localRow,arcs,links,edgeRow]; omega
  | cons x t ih =>
    have he : arcs a (x::t) = (a,some x)::arcs (some x) t := rfl
    specialize ih (some x)
    simp only [Option.elim_some] at ih
    rw [localRow,he,List.map_cons,List.sum_cons,ih]
    simp only [edgeRow,Option.elim_some]
    omega

def totals (T h : ℕ) (ws u v : Gaps) (es : List Arc) : Bin h :=
  fun k => ws.count (T+k.val) + ∑ j ∈ range (T/2+1),
    (row T v j k.val + (es.map (edgeRow T j k.val u v)).sum)

noncomputable def edgeTest (T : ℕ) (ws u v : Gaps) (P : Bin h → Bool) (es : List Arc) : ℤ :=
  if (∀ e ∈ es, guard (color T (h+1)) e.1 e.2) ∧
    (AdjOk T v ∧ ∀ e ∈ es, edgeOk T u v e) ∧ P (totals T h ws u v es) then 1 else 0

theorem edge_read (ws u v : Gaps) (P : Bin h → Bool) (t : List Token) :
    edgeTest T ws u v P (arcs none t) = portTest T ws u v P t := by
  have he : ports T h ws u v t = totals T h ws u v (arcs none t) := by
    funext k
    exact congrArg (_ + ·) (sum_congr rfl fun j _ => sum_edges T j k.val u v none t)
  have hv := valid_edges T u v none t
  simp only [Option.elim_none] at hv
  unfold portTest edgeTest
  rw [he,hv,path_iff]
  unfold guards
  split_ifs <;> rfl

lemma edge_perm (ws u v : Gaps) (P : Bin h → Bool) {l r : List Arc} (e : l.Perm r) :
    edgeTest T ws u v P l = edgeTest T ws u v P r := by
  have he : totals T h ws u v l = totals T h ws u v r := by
    funext k
    unfold totals
    exact congrArg (_ + ·) (sum_congr rfl fun j _ => congrArg (_ + ·) (e.map _).sum_eq)
  unfold edgeTest
  simp only [he,e.mem_iff]

end SignedCover
#print axioms SignedCover.edge_read
#print axioms SignedCover.edge_perm
