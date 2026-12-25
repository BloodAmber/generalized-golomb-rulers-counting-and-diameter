import Counting.Complements.BandState
import Counting.Complements.BandFrozen

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

def kernel (T x D : ℕ) (F : State → ℝ) (R : State) :=
  R (fun a b => F (change T x R a b)) (fun _ _ => 0) / D

variable {T c : ℕ} {x : Item} {xs l : List Item}

lemma insert_walk (ha : AdjOkItem T l) (hp : ∀ y ∈ l, 0 < y.1)
    (hr : ∀ y ∈ l, x.1+y.1 ≥ T ↔ 2*y.1 ≥ T)
    (F : List Item → ℝ) (g : Cost)
    (he : ∀ s t : List Item, l=s++t → AdjOkItem T (s++x::t) →
      F (s++x::t) = g (shade T c ((s.map Prod.fst).getLast?.getD 0))
        (shade T c ((t.map Prod.fst).head?.getD 0))) :
    ((validInsertions T x l).map F).sum = state T c (l.map Prod.fst) g (fun _ _ => 0) := by
  classical
  rw [validInsertions,filter_sum _ _ _ 0, mul_zero,zero_add]
  apply insert_sum
  intro s t h
  subst l
  have hh := legal s t ha hp hr
  simp only [toll,free,ite_self,add_zero,sub_zero]
  split
  next h =>
    have hv := (adjOkItemB_eq_true_iff _ _).mp h
    rw [if_pos (hh.mp hv)]
    exact he s t rfl hv
  next h =>
    rw [if_neg (fun h' => h ((adjOkItemB_eq_true_iff _ _).mpr (hh.mpr h')))]

lemma advance (hc : 0 < c) (hx : c ≤ stage T x.1)
    (hv : ValidOrder T (x::xs)) (hp : ∀ y ∈ xs, 0 < y.1)
    (hw : l ∈ buildValid T xs) (F : State → ℝ) :
    avg (validInsertions T x l) (fun p => F (state T c (p.map Prod.fst))) =
    kernel T x.1 (slots T x xs) F (state T c (l.map Prod.fst)) := by
  obtain ⟨hperm,ha,hr,hN⟩ := branch_data hv hw
  have hp' : ∀ y ∈ l, 0 < y.1 := fun y hy => hp y (hperm.mem_iff.mp hy)
  unfold avg kernel
  rw [hN]
  congr 1
  apply insert_walk ha hp' hr
  intro s t he hh
  subst l
  obtain ⟨hl,hu⟩ := (legal s t ha hp' hr).mp hh
  simp only [List.map_append,List.map_cons]
  rw [state_edit hc hx _ _ hl hu]

lemma initial (hc : 0 < c) (hs : ∀ y ∈ xs, stage T y.1 < c)
    (hv : ValidOrder T xs) (hp : ∀ y ∈ xs, 0 < y.1)
    (hw : l ∈ buildValid T xs) :
    state T c (l.map Prod.fst) =
      (fun g _ => (slots T (T/2,0) xs:ℝ)*g 0 0) := by
  have hv' : ValidOrder T ((T/2,0)::xs) :=
    ⟨fun y _ => by simp only; omega,hv⟩
  obtain ⟨hperm,ha,hr,hN⟩ := branch_data hv' hw
  have hp' : ∀ y ∈ l, 0 < y.1 := fun y hy => hp y (hperm.mem_iff.mp hy)
  have hz : ∀ a ∈ 0 :: l.map Prod.fst ++ [0], stage T a < c := by
    intro a h
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at h
    have ht : stage T 0 < c := by simpa [stage]
    rcases h with (rfl|⟨y,hy,rfl⟩)|rfl
    · exact ht
    · exact hs _ (hperm.mem_iff.mp hy)
    · exact ht
  funext g k
  have h := insert_walk (c:=c) ha hp' hr (fun _ => g 0 0) (fun _ _ => g 0 0)
    (fun _ _ _ _ => rfl)
  rw [List.map_const',List.sum_replicate,nsmul_eq_mul,hN] at h
  rw [h]
  apply walk_congr
  intro a ha' b hb'
  simp [toll,shade,not_le.mpr (hz a ha'),not_le.mpr (hz b hb')]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.insert_walk
#print axioms ComplementPairs.Stage.advance
#print axioms ComplementPairs.Stage.initial
