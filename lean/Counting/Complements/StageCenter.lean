import Counting.Complements.StageBranch

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

def touch (b : ℕ) (u : ℝ) (a c : ℕ) : ℝ :=
  if a=b ∨ c=b then u else 0

lemma touch_sum (b : ℕ) (hb : 0 < b) (u : ℝ) (l : List ℕ) :
    walk (touch b u) 0 l = (2*(l.count b:ℝ)-edges b b l)*u := by
  have hh (a c : ℕ) : touch b u a c =
      ((if a=b then (1:ℝ) else 0) + (if c=b then 1 else 0) - atom b b a c)*u := by
    by_cases ha : a=b <;> by_cases hc : c=b <;> simp [touch,atom,ha,hc]
  have h (a : ℕ) (s : List ℕ) : walk (touch b u) a s =
      (walk (fun y _ => if y=b then 1 else 0) a s +
      walk (fun _ y => if y=b then 1 else 0) a s - walk (atom b b) a s)*u := by
    induction s generalizing a with
    | nil => exact hh a 0
    | cons c s ih => simp only [walk,ih,hh]; ring
  rw [h,walk_left,walk_right _ _ hb,walk_atom,strip _ _ _ hb.ne' hb.ne',if_neg (Ne.symm hb.ne')]
  ring

def middle (B D : ℕ) (F : Test) : Test := fun _ _ z =>
  (D*F z z z + (2*(B:ℝ)-z)*(F (z+1) (z+1) (z+1) - F z z z))/D

lemma center_step {T i : ℕ} {x : Item} {xs l : List Item} (hi : 0 < i)
    (hl : 2*i=T) (hx : stage T x.1 = i)
    (hv : ValidOrder T (x::xs)) (hp : ∀ y ∈ xs, 0 < y.1)
    (hw : l ∈ buildValid T xs) (F : Test) :
    avg (validInsertions T x l) (read i i F) =
      read i i (middle ((xs.map Prod.fst).count i) (slots T x xs) F) l := by
  obtain ⟨hperm,ha,hr,hN⟩ := branch_data hv hw
  have hx' : x.1 = i := by unfold stage at hx; omega
  let z := edges i i (l.map Prod.fst)
  let u := F (z+1) (z+1) (z+1) - F z z z
  let g := fun p : List Item => if adjOkItemB T p then read i i F p - F z z z else 0
  have hg : ((insertAll x l).map g).sum = walk (touch i u) 0 (l.map Prod.fst) := by
    apply insert_sum
    intro s t he
    have hp' : ∀ y ∈ l, 0 < y.1 := fun y hy => hp y (hperm.mem_iff.mp hy)
    rw [he] at ha hp' hr
    have heq := legal s t ha hp' hr
    have hadd := adjacent s t ha
    have h := edit hi hi s t x
    simp only [hx',and_true,true_and] at h
    unfold g touch
    split
    next =>
      simp only [u,z,read]
      rw [he]
      split
      next ht =>
        rw [show edges i i ((s++x::t).map Prod.fst) = edges i i ((s++t).map Prod.fst)+1
          by split_ifs at h <;> omega]
      next ht =>
        rw [show edges i i ((s++x::t).map Prod.fst) = edges i i ((s++t).map Prod.fst)
          by split_ifs at h <;> omega,sub_self]
    next hv' =>
      have hh : ¬ AdjOkItem T (s++x::t) := fun h' => hv' ((adjOkItemB_eq_true_iff _ _).mpr h')
      rw [heq] at hh
      rw [if_neg (by omega)]
  unfold avg
  rw [hN,validInsertions,filter_sum _ _ _ (F z z z)]
  rw [touch_sum i hi, (hperm.map Prod.fst).count_eq] at hg
  rw [show ((insertAll x l).filter (adjOkItemB T)).length = slots T x xs from hN,hg]
  rfl

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.touch_sum
#print axioms ComplementPairs.Stage.center_step
