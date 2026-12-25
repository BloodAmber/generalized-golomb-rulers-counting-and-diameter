import Counting.Complements.SignedHistogram

namespace SignedCover
open Equiv Equiv.Perm Finset
variable {α β : Type}

def links (r : α) : α → List α → List (α × α)
  | x, [] => [(x,r)]
  | x, y::l => (x,y)::links r y l

lemma links_map (f : α → β) (r x : α) (l : List α) :
    (links r x l).map (Prod.map f f) = links (f r) (f x) (l.map f) := by
  induction l generalizing x <;> simp_all [links]

variable [DecidableEq α]

lemma links_aux (r x : α) (l b : List α) (h : (x::(l ++ (r::b))).Nodup) :
    ((x::l).map (fun a => (a,(x::(l ++ (r::b))).formPerm a))) = links r x l := by
  induction l generalizing x b with
  | nil => simp only [List.nil_append,List.map_cons,List.map_nil,links,List.formPerm_apply_head _ _ _ h]
  | cons y l ih =>
    rw [List.cons_append] at h ⊢
    rw [List.map_cons,List.formPerm_apply_head _ _ _ h,links]
    have hr := List.formPerm_rotate_one _ h
    have hn := (List.nodup_rotate (n:=1)).mpr h
    simp only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,List.append_assoc] at hr hn
    rw [← hr]
    exact congrArg (List.cons (x,y)) (ih y (b++[x]) hn)

lemma links_cycle (r : α) (l : List α) (h : (r::l).Nodup) :
    ((r::l).map (fun a => (a,(r::l).formPerm a))) = links r r l := by
  cases l with
  | nil => simp [links]
  | cons y l =>
    rw [List.map_cons,List.formPerm_apply_head _ _ _ h,links]
    have hr := List.formPerm_rotate_one _ h
    have hn := (List.nodup_rotate (n:=1)).mpr h
    simp only [List.rotate_cons_succ,List.rotate_zero,List.cons_append] at hr hn
    rw [← hr]
    exact congrArg (List.cons (r,y)) (links_aux r y l [] hn)

variable [Fintype α]

lemma cycle_edges (r : α) (p : Perm α) (hp : p ∈ covers α) (hc : p.IsCycle) :
    (Finset.univ.toList.map (fun a => (a,p a))).Perm
      (links r r (p.toList r).tail) := by
  let v := (univ.erase r).toList
  have hn : (r::v).Nodup := by simp [v,Finset.nodup_toList]
  have ha : ∀ a, a ∈ r::v := by intro a; by_cases h : a = r <;> simp [v,h]
  obtain ⟨l,hl,he⟩ := unroot hn ha hp hc
  have hne : v ≠ [] := by
    intro hz
    rw [hz] at hl
    have h0 := (mem_filter.mp hp).2 r
    rw [← he,List.Perm.eq_nil hl] at h0
    simp at h0
  have ht := rooted hn ha hne hl
  have hperm : (univ : Finset α).toList.Perm (r::l) :=
    ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hn).mpr (fun a =>
      iff_of_true (by simp) (ha a))).trans (hl.cons r).symm
  rw [← he,ht.2.2,List.tail_cons,← links_cycle r l ((hl.cons r).nodup_iff.mpr hn)]
  exact hperm.map _

end SignedCover
#print axioms SignedCover.cycle_edges
