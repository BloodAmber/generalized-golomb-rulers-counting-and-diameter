import Counting.Complements.StageStable
import Counting.Complements.StageCharge
import Counting.Complements.StageProduct

namespace ComplementPairs.Stage
open Adjacency

lemma end_stage {T i : ℕ} (L : List ℕ) (h : ∀ y ∈ L, stage T y ≤ i) :
    stage T (L.getLast?.getD 0) ≤ i ∧ stage T (L.head?.getD 0) ≤ i := by
  cases L with
  | nil => simp [stage]
  | cons a l =>
    refine ⟨?_,h a (by simp)⟩
    rw [List.getLast?_eq_getLast (by simp),Option.getD_some]
    exact h _ (List.getLast_mem _)

variable {T i : ℕ} {x : Item} {xs l : List Item}

lemma local_step (hi : 0 < i) (hl : 2*i<T) (hx : stage T x.1 = i)
    (hv : ValidOrder T (x::xs)) (ho : Sorted T (x::xs)) (hp : ∀ y ∈ xs, 0 < y.1)
    (hw : l ∈ buildValid T xs) (F : Test) :
    avg (validInsertions T x l) (read i (T-i) F) =
      read i (T-i) (step i x.1 ((xs.map Prod.fst).count (T-i)) (slots T x xs) F) l := by
  obtain ⟨hperm,ha,hr,hN⟩ := branch_data hv hw
  let b := T-i
  have hb : 0 < b := by unfold b; omega
  let f : Table := fun u v =>
    read i b (fun p q z => act i x.1 F p q z u v) l
  let g := fun p : List Item => if adjOkItemB T p then read i b F p - f false false else 0
  have hg : ((insertAll x l).map g).sum = walk (delta i b f) 0 (l.map Prod.fst) := by
    apply insert_sum
    intro s t he
    have hp' : ∀ y ∈ l, 0 < y.1 := fun y hy => hp y (hperm.mem_iff.mp hy)
    have hs : ∀ a ∈ l.map Prod.fst, stage T a ≤ i := by
      intro a h
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact ((List.pairwise_cons.mp ho).1 y (hperm.mem_iff.mp hy)).trans_eq hx
    rw [he,List.map_append] at hs
    rw [he] at ha hp' hr
    have heq := legal s t ha hp' hr
    unfold g
    split
    next hv' =>
      obtain ⟨hu,hv''⟩ := heq.mp ((adjOkItemB_eq_true_iff _ _).mp hv')
      rw [update hi hl (b:=b) rfl hx s t F hu hv'']
      have hh := live hi hl (b:=b) hu hv'' f
      unfold f at hh ⊢
      rw [he] at hh ⊢
      exact hh
    next hv' =>
      exact (dead hi hl (b:=b) rfl
        (end_stage (s.map Prod.fst) (fun y hy => hs y (List.mem_append_left _ hy))).1
        (end_stage (t.map Prod.fst) (fun y hy => hs y (List.mem_append_right _ hy))).2
        (adjacent s t ha) (fun h => hv' ((adjOkItemB_eq_true_iff _ _).mpr (heq.mpr h))) f).symm
  unfold avg
  rw [hN,validInsertions,filter_sum _ _ _ (f false false)]
  unfold delta at hg
  rw [charge_sum hi hb, (hperm.map Prod.fst).count_eq] at hg
  rw [show ((insertAll x l).filter (adjOkItemB T)).length = slots T x xs from hN,hg]
  rfl

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.end_stage
#print axioms ComplementPairs.Stage.local_step
