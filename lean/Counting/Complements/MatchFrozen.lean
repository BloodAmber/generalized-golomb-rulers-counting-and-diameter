import Counting.Complements.MatchScreenMean

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

def residual (T i : ℕ) (w : List ℕ) :=
  edges (T-i) (T-i) (early T (i+1) w)

def record (T i : ℕ) (F : Test) (w : List ℕ) :=
  F (edges i (T-i) w) (edges (T-i) i w) (residual T i w)

def marked (T i : ℕ) (F : Test) (l : List Item) := record T i F (l.map Prod.fst)

open ComplementPairs
variable {x : Item} {xs l p : List Item}

lemma marked_live (h : ∀ y ∈ l, stage T y.1 ≤ i) (F : Test) :
    marked T i F l = ComplementPairs.Stage.read i (T-i) F l := by
  have he : early T (i+1) (l.map Prod.fst) = l.map Prod.fst := by
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    exact decide_eq_true (Nat.lt_succ_of_le (h y hy))
  unfold marked record residual
  rw [he]
  rfl

lemma live_order (hv : ValidOrder T (x::xs)) (ho : Sorted T (x::xs))
    (hw : l ∈ buildValid T xs) (hx : stage T x.1 ≤ i) :
    (∀ y ∈ l, stage T y.1 ≤ i) ∧
    ∀ p ∈ validInsertions T x l, ∀ y ∈ p, stage T y.1 ≤ i := by
  have h (y) (hy : y ∈ l) :=
    ((List.pairwise_cons.mp ho).1 y ((branch_data hv hw).1.mem_iff.mp hy)).trans hx
  refine ⟨h,?_⟩
  intro p hp y hy
  have e := (perm_of_mem_insertAll ((mem_validInsertions_iff _ _ _ _).mp hp).1).mem_iff.mp hy
  rcases List.mem_cons.mp e with rfl|he
  · exact hx
  exact h y he

lemma locked (hi : 0 < i) (hl : 2*i≤T) (hne : i ≠ stage T x.1)
    (hv : ValidOrder T (x::xs)) (ho : Sorted T (x::xs))
    (hp : ∀ y ∈ xs, 0 < y.1) (hw : l ∈ buildValid T xs)
    (F : Test) (h : p ∈ validInsertions T x l) :
    marked T i F p = marked T i F l := by
  rcases lt_or_gt_of_ne hne with ht|ht
  · have he : early T (i+1) (p.map Prod.fst) = early T (i+1) (l.map Prod.fst) := by
      obtain ⟨s,t,rfl,rfl⟩ := mem_insertAll_iff.mp ((mem_validInsertions_iff _ _ _ _).mp h).1
      simp [early,show ¬stage T x.1 < i+1 by omega]
    unfold marked record residual
    rw [he]
    exact stable hi hl hne hv ho hp hw
      (F:=fun a b _ => F a b (residual T i (l.map Prod.fst))) (by intro _ _ _ _; rfl) h
  · obtain ⟨h1,h2⟩ := live_order hv ho hw ht.le
    rw [marked_live (h2 p h),marked_live h1]
    exact stable hi hl hne hv ho hp hw (by omega) h

theorem marked_factor {T : ℕ} {S : Finset ℕ} (hS : ∀ i ∈ S, 0 < i ∧ 2*i≤T)
    (ord : List Item) (hv : ValidOrder T ord) (ho : Sorted T ord)
    (hp : ∀ y ∈ ord, 0 < y.1) (hn : 0 < (buildValid T ord).length)
    (F : ℕ → Test) :
    avg (buildValid T ord) (fun l => ∏ i ∈ S, marked T i (F i) l) =
      ∏ i ∈ S, value T i ord (F i) := by
  induction ord generalizing F with
  | nil => simp [avg,buildValid,marked,record,residual,early,value,edges]
  | cons x xs ih =>
    have he : (buildValid T (x::xs)).length = slots T x xs * (buildValid T xs).length := by
      rw [length_buildValid T hv,orderProduct,length_buildValid T hv.2,slots]
    rw [he] at hn
    have hD := Nat.pos_of_ne_zero (fun h : slots T x xs = 0 => by simp [h] at hn)
    have hL := Nat.pos_of_ne_zero (fun h : (buildValid T xs).length = 0 => by simp [h] at hn)
    have hp' : ∀ y ∈ xs, 0 < y.1 := fun y hy => hp y (by simp [hy])
    let G := fun i => pull T i x xs (F i)
    have hr := ih hv.2 (List.pairwise_cons.mp ho).2 hp' hL G
    simp only [value]
    apply Eq.trans _ hr
    rw [buildValid,avg_flat (n:=slots T x xs) (fun p h => (branch_data hv h).2.2.2)]
    apply avg_congr
    intro l hw
    have hc : 0 < (validInsertions T x l).length := by
      rw [(branch_data hv hw).2.2.2]; exact hD
    have hs (i : ℕ) (hi : i ∈ S) (hne : i ≠ stage T x.1) :=
      fun p (h : p ∈ validInsertions T x l) =>
        locked (hS i hi).1 (hS i hi).2 hne hv ho hp' hw (F i) h
    rw [avg_prod hc S (stage T x.1) (fun i => marked T i (F i)) (by
      intro i hi hne p h q h'
      exact (hs i hi hne p h).trans (hs i hi hne q h').symm)]
    apply prod_congr rfl
    intro i hi
    unfold G
    by_cases heq : i = stage T x.1
    · obtain ⟨h1,h2⟩ := live_order hv ho hw heq.ge
      rw [avg_congr (fun p h => marked_live (h2 p h) (F i)),marked_live h1]
      unfold pull
      rw [if_pos heq]
      split
      next he =>
        rw [show T-i=i by omega]
        exact center_step (hS i hi).1 he heq.symm hv hp' hw (F i)
      next he =>
        exact local_step (hS i hi).1 (lt_of_le_of_ne (hS i hi).2 he) heq.symm hv ho hp' hw (F i)
    · rw [pull,if_neg heq]
      exact avg_fixed hc (hs i hi heq)
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.locked
#print axioms SlotMatch.Cut.marked_factor
