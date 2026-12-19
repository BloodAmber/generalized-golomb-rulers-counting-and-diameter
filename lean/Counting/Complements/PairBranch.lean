import Counting.Complements.PairEvent
namespace ComplementPairs
open Adjacency Finset Classical
noncomputable section

lemma binary_sum {α : Type} (L : List α) (P : α → Bool) (F : α → ℝ) (a b : ℝ)
    (h : ∀ p ∈ L, F p = if P p then b else a) :
    (L.map F).sum = ((L.length:ℝ)-L.countP P)*a+(L.countP P:ℝ)*b := by
  induction L with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons,h p (by simp),ih (fun x hx => h x (by simp [hx])),
      List.countP_cons,List.length_cons]
    split <;> push_cast <;> ring

variable {T : ℕ} {x : Item} {xs l : List Item} {S : Finset ℕ}

lemma branch_data (hv : ValidOrder T (x::xs)) (hl : l ∈ buildValid T xs) :
    l.Perm xs ∧ AdjOkItem T l ∧
    (∀ y ∈ l, x.1+y.1 ≥ T ↔ 2*y.1 ≥ T) ∧
    (validInsertions T x l).length = slots T x xs := by
  obtain ⟨hp,ha⟩ := mem_buildValid_sound T hl
  have hr := fun y (hy : y ∈ l) => hv.1 y (hp.mem_iff.mp hy)
  have hn := noAdjBad_of_adjOkItem T x ha (fun y hy hxy => by have := hr y hy; omega)
  exact ⟨hp,ha,hr,by rw [length_validInsertions T x l ha hn,hp.length_eq,hp.countP_eq,slots]⟩

lemma branch_hits (hv : ValidOrder T (x::xs)) (ho : ordered T (x::xs))
    (hx : 2*x.1<T) (hl : l ∈ buildValid T xs) :
    (validInsertions T x l).countP (hit T x l) + score T x.1 l =
      (xs.map Prod.fst).count (T-x.1) := by
  obtain ⟨hp,ha,hr,_⟩ := branch_data hv hl
  rw [hit_slots hx l ha (fun y hy => (List.pairwise_cons.mp ho).1 y (hp.mem_iff.mp hy) hx) hr]
  exact (hp.map Prod.fst).count_eq _

lemma event_pin (hs : x.1 ∈ S) (k : ℕ → ℕ) (l : List Item) :
    (score T x.1 l:ℝ)*event T S k l = (k x.1:ℝ)*event T S k l := by
  unfold event
  split
  next h => rw [h _ hs]
  · simp

lemma branch_sum (hv : ValidOrder T (x::xs)) (ho : ordered T (x::xs))
    (hS : ∀ i ∈ S, 2*i<T) (hs : x.1 ∈ S) (k : ℕ → ℕ)
    (hl : l ∈ buildValid T xs) :
    let m : ℝ := slots T x xs
    let b : ℝ := (xs.map Prod.fst).count (T-x.1)
    ((validInsertions T x l).map (event T S k)).sum =
      (m-b+k x.1)*event T S k l +
      (if k x.1 = 0 then 0 else b-((k x.1-1:ℕ):ℝ))*event T S (prev k x.1) l := by
  intro m b
  obtain ⟨_,_,hr,hN⟩ := branch_data hv hl
  have hh := branch_hits hv ho (hS _ hs) hl
  have he : ((validInsertions T x l).countP (hit T x l):ℝ) = b - score T x.1 l := by
    unfold b; rw [eq_sub_iff_add_eq]; exact_mod_cast hh
  rw [binary_sum _ (hit T x l) _ _ _ (fun p hp => event_step hS hs hr hp k),he,hN]
  have h1 := event_pin (T:=T) hs k l
  have h2 := event_pin (T:=T) hs (prev k x.1) l
  rw [show prev k x.1 x.1 = k x.1-1 by simp [prev]] at h2
  unfold m
  split <;> linarith

end
end ComplementPairs
#print axioms ComplementPairs.branch_sum
