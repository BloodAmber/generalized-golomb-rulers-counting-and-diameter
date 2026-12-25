import Counting.Complements.StageSum
import Counting.Complements.StageOrder

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

abbrev Test := ℕ → ℕ → ℕ → ℝ

def read (i b : ℕ) (F : Test) (l : List Item) :=
  let w := l.map Prod.fst
  F (edges i b w) (edges b i w) (edges b b w)

def act (i x : ℕ) (F : Test) (p q z : ℕ) (left right : Bool) :=
  let u := left.toNat
  let v := right.toNat
  if x=i then F (p+v) (q+u) (z-u*v)
  else F p q (z+u+v-u*v)

lemma edit {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (s t : List Item) (x : Item) :
    let a := (s.map Prod.fst).getLast?.getD 0
    let c := (t.map Prod.fst).head?.getD 0
    edges u v ((s++x::t).map Prod.fst) + (if a=u ∧ c=v then 1 else 0) =
    edges u v ((s++t).map Prod.fst) + (if a=u ∧ x.1=v then 1 else 0) +
      (if x.1=u ∧ c=v then 1 else 0) := by
  have h := insert_edges u v 0 0 x.1 (s.map Prod.fst) (t.map Prod.fst)
  rw [strip _ _ _ hu.ne' hv.ne',strip _ _ _ hu.ne' hv.ne'] at h
  simpa only [List.map_append,List.map_cons] using h

def free (T a : ℕ) := a=0 ∨ 2*a ≥ T

lemma update {T i b : ℕ} {x : Item} (hi : 0 < i) (hl : 2*i < T)
    (hb : b=T-i) (hx : stage T x.1 = i)
    (s t : List Item) (F : Test)
    (ha : free T ((s.map Prod.fst).getLast?.getD 0))
    (hc : free T ((t.map Prod.fst).head?.getD 0)) :
    read i b F (s++x::t) = read i b
      (fun p q z => act i x.1 F p q z
        (decide ((s.map Prod.fst).getLast?.getD 0 = b))
        (decide ((t.map Prod.fst).head?.getD 0 = b))) (s++t) := by
  have hp : 0 < b := by omega
  have h1 := edit hi hp s t x
  have h2 := edit hp hi s t x
  have h3 := edit hp hp s t x
  unfold stage at hx
  unfold free at ha hc
  have hn : (s.map Prod.fst).getLast?.getD 0 ≠ i := by omega
  have hm : (t.map Prod.fst).head?.getD 0 ≠ i := by omega
  have he : x.1 = i ∨ x.1 = b := by omega
  simp only [read,act,hn,hm,false_and,and_false,if_false,add_zero] at h1 h2 h3 ⊢
  rcases he with he|he <;>
    by_cases hu : (s.map Prod.fst).getLast?.getD 0 = b <;>
    by_cases hv : (t.map Prod.fst).head?.getD 0 = b <;>
    simp only [he,hu,hv,show b ≠ i by omega,show i ≠ b by omega,
      true_and,and_true,and_false,false_and,if_true,if_false,decide_true,decide_false,
      Bool.toNat_true,Bool.toNat_false] at h1 h2 h3 ⊢ <;>
    congr 1 <;> omega

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.edit
#print axioms ComplementPairs.Stage.update
