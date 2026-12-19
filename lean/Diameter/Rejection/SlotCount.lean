import Diameter.Rejection.LowHits

namespace Sharpness
open Adjacency

theorem count_before {T : Nat} {x : Item} (hx : 2*x.1 < T)
    (l : List Item) (ha : AdjOkItem T l)
    (hl : ∀ y ∈ l, 2*y.1 < T → y.1 ≤ x.1)
    (P : List Item → Bool) (credit : Nat)
    (front : ∀ y r, l = y::r → x.1 + y.1 = T → credit = 0 → P (x::y::r))
    (inner : ∀ (s : List Item) (a y : Item) r, l = s++a::y::r →
      2*a.1 ≥ T → x.1+y.1=T → P (s++a::x::y::r)) :
    (l.map Prod.fst).count (T-x.1) ≤
      (insertAll x l).countP P + (l.map Prod.fst).count x.1 + credit := by
  induction l generalizing P credit with
  | nil => simp
  | cons a l ih =>
    have ha' : AdjOkItem T l := by cases l with | nil => trivial | cons => exact ha.2
    have hl' : ∀ y ∈ l, 2*y.1 < T → y.1 ≤ x.1 :=
      fun y hy => hl y (List.mem_cons_of_mem _ hy)
    let c := if a.1=x.1 then 1 else 0
    have aux := ih ha' hl' (P ∘ (a::·)) c (by
      intro y r he hy hc
      subst l
      have he' : a.1 ≠ x.1 := by intro h; simp [c,h] at hc
      have hadj : T ≤ a.1+y.1 := ha.1
      have hle := hl a (by simp)
      exact inner [] a y r rfl (by omega) hy) (by
      intro s u y r he hu hy
      exact inner (a::s) u y r (by simp [he]) hu hy)
    have hfront : (if a.1 = T-x.1 then 1 else 0) ≤
        (if P (x::a::l) then 1 else 0) + credit := by
      split
      next h =>
        by_cases hz : credit = 0
        · rw [if_pos (front a l rfl (by omega) hz)]; omega
        · omega
      · omega
    simp only [List.map_cons,List.count_cons,beq_iff_eq,insertAll,List.countP_cons,
      List.countP_map]
    unfold c at aux
    omega

theorem insert_adj {T : Nat} {x a y : Item} (s r : List Item)
    (ha : AdjOkItem T (s++a::y::r)) (ha' : T ≤ x.1 + a.1) (hy : x.1 + y.1 = T) :
    AdjOkItem T (s++a::x::y::r) := by
  induction s with
  | nil => exact ⟨by omega,by omega,ha.2⟩
  | cons b s ih =>
    cases s with
    | nil => exact ⟨ha.1,ih ha.2⟩
    | cons => exact ⟨ha.1,ih ha.2⟩

def gain (T : Nat) (l p : List Item) : Bool :=
  decide (hits T (l.map Prod.fst) < hits T (p.map Prod.fst))

theorem gain_count {T : Nat} {x : Item} (hx : 2*x.1 < T)
    (l : List Item) (ha : AdjOkItem T l)
    (hl : ∀ y ∈ l, 2*y.1 < T → y.1 ≤ x.1)
    (hrel : ∀ y ∈ l, x.1 + y.1 ≥ T ↔ 2*y.1 ≥ T) :
    (l.map Prod.fst).count (T-x.1) ≤
      (validInsertions T x l).countP (gain T l) + (l.map Prod.fst).count x.1 := by
  let P := fun p => adjOkItemB T p && gain T l p
  have ok (s : List Item) (y : Item) (r : List Item) (he : l = s++y::r)
      (hy : x.1+y.1=T) (had : AdjOkItem T (s++x::y::r)) : P (s++x::y::r) := by
    simp only [P,Bool.and_eq_true,adjOkItemB_eq_true_iff,gain,decide_eq_true_eq]
    refine ⟨had,?_⟩
    subst l
    apply hits_extra s r hx hy _ hrel
    rw [mem_validInsertions_iff,mem_insertAll_iff]
    exact ⟨⟨s,y::r,rfl,rfl⟩,had⟩
  have hc := count_before hx l ha hl P 0 (by
    intro y r he hy _
    subst l
    exact ok [] y r rfl hy ⟨by omega,ha⟩) (by
    intro s a y r he ha' hy
    subst l
    have hh := (hrel a (by simp)).mpr ha'
    simpa using ok (s++[a]) y r (by simp) hy (by simpa using insert_adj s r ha hh hy))
  simpa [validInsertions,List.countP_eq_length_filter,List.filter_filter,P,Bool.and_comm] using hc

end Sharpness
#print axioms Sharpness.count_before
#print axioms Sharpness.gain_count
