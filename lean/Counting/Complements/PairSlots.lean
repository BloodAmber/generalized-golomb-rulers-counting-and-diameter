import Counting.Complements.PairInserts
namespace ComplementPairs
open Adjacency
variable {T : ℕ} {x : Item}

lemma blocked (hx : 2*x.1<T) (a : Item) (l : List Item)
    (ha : AdjOkItem T (a::l)) (hl : 2*a.1 < T → a.1 ≤ x.1) :
    score T x.1 (a::l) = score T x.1 l + if 2*a.1 ≥ T then 0 else target T x l := by
  cases l with
  | nil => simp [score,pairs,target]
  | cons b r =>
    have hh : T ≤ a.1+b.1 := ha.1
    simp only [score,List.map_cons,pairs,target]
    split_ifs <;> omega

lemma exact_slots (hx : 2*x.1<T) (l : List Item) (ha : AdjOkItem T l)
    (hl : ∀ y ∈ l, 2*y.1 < T → y.1 ≤ x.1)
    (P : List Item → Bool) (ok : Prop) [Decidable ok]
    (front : P (x::l) = true ↔ ok ∧ target T x l = 1)
    (inner : ∀ (s : List Item) (a : Item) r, l = s++a::r →
      (P (s++a::x::r) = true ↔ 2*a.1 ≥ T ∧ target T x r = 1)) :
    (insertAll x l).countP P + score T x.1 l + (if ok then 0 else target T x l) =
      (l.map Prod.fst).count (T-x.1) := by
  induction l generalizing P ok with
  | nil =>
    have h : P [x] = false := by simpa [target] using front
    simp [insertAll,h,score,pairs,target]
  | cons a l ih =>
    have ha' : AdjOkItem T l := by cases l with | nil => trivial | cons => exact ha.2
    have hl' := fun y (hy : y ∈ l) => hl y (List.mem_cons_of_mem _ hy)
    have ht := ih ha' hl' (P ∘ (a::·)) (2*a.1 ≥ T) (inner [] a l rfl)
      (fun s b r h => inner (a::s) b r (by simp [h]))
    have hf : (if P (x::a::l) then 1 else 0) + (if ok then 0 else target T x (a::l)) =
        if a.1=T-x.1 then 1 else 0 := by
      have he : a.1=T-x.1 ↔ x.1+a.1=T := by omega
      by_cases h1 : x.1+a.1=T <;> by_cases h2 : ok <;>
        simp [front,target,h1,h2,he]
    rw [blocked hx a l ha (hl a (by simp))]
    simp only [insertAll,List.countP_cons,List.countP_map,List.map_cons,List.count_cons,
      beq_iff_eq]
    omega

theorem hit_slots (hx : 2*x.1<T) (l : List Item) (ha : AdjOkItem T l)
    (hl : ∀ y ∈ l, 2*y.1 < T → y.1 ≤ x.1)
    (hr : ∀ y ∈ l, x.1+y.1 ≥ T ↔ 2*y.1 ≥ T) :
    (validInsertions T x l).countP (hit T x l) + score T x.1 l =
      (l.map Prod.fst).count (T-x.1) := by
  let P := fun p => adjOkItemB T p && hit T x l p
  have hf : P (x::l) = true ↔ True ∧ target T x l = 1 := by
    unfold P
    rw [show (adjOkItemB T (x::l) && hit T x l (x::l)) = true ↔ _ from
      hit_iff hx [] l (by simp),true_and]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    cases l with
    | nil => trivial
    | cons a l =>
      simp [target] at h
      exact ⟨by omega,ha⟩
  have hi (s : List Item) (a : Item) (r : List Item) (he : l=s++a::r) :
      P (s++a::x::r) = true ↔ 2*a.1 ≥ T ∧ target T x r = 1 := by
    subst l
    have ht := hit_iff hx (s++[a]) r (fun y hy => hr y (by simp at hy ⊢; tauto))
    simp only [List.append_assoc,List.singleton_append] at ht
    unfold P
    rw [ht]
    apply and_congr_left
    intro hh
    cases r with
    | nil => simp [target] at hh
    | cons y r =>
      simp [target] at hh
      exact insert_ok s a y r ha hh (hr a (by simp))
  have ht := exact_slots hx l ha hl P True hf hi
  simpa [validInsertions,List.countP_eq_length_filter,List.filter_filter,P,Bool.and_comm] using ht

end ComplementPairs
#print axioms ComplementPairs.hit_slots
