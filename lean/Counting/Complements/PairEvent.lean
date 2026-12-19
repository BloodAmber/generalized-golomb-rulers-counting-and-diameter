import Counting.Complements.DrawModel
namespace ComplementPairs
open Adjacency Finset Classical
noncomputable section

def event (T : ℕ) (S : Finset ℕ) (k : ℕ → ℕ) (l : List Item) : ℝ :=
  if ∀ i ∈ S, score T i l = k i then 1 else 0

def prev (k : ℕ → ℕ) (j : ℕ) (i : ℕ) := if i=j then k i-1 else k i

variable {T : ℕ} {x : Item} {S : Finset ℕ} {l p : List Item}

lemma pair_delta {i : ℕ} (hi : 2*i<T)
    (hr : ∀ y ∈ l, x.1+y.1 ≥ T ↔ 2*y.1 ≥ T) (hp : p ∈ validInsertions T x l) :
    score T i p = score T i l + if x.1=i ∧ hit T x l p then 1 else 0 := by
  rw [mem_validInsertions_iff,mem_insertAll_iff] at hp
  obtain ⟨⟨s,r,rfl,rfl⟩,ha⟩ := hp
  have he := insert_score hi s r ha (fun y hy => hr y (by simp [hy]))
  by_cases h : x.1=i
  · subst i
    have hh : target T x r ≤ 1 := by cases r <;> simp [target]; split <;> simp
    simp only [hit,decide_eq_true_eq,true_and,if_pos rfl,he] at *
    split_ifs at * <;> omega
  · simp [he,h]

lemma change_event (hs : x.1 ∈ S) (k : ℕ → ℕ) :
    (∀ i ∈ S, score T i l + (if x.1=i then 1 else 0) = k i) ↔
      k x.1 ≠ 0 ∧ ∀ i ∈ S, score T i l = prev k x.1 i := by
  constructor
  · intro h
    have hx := h _ hs
    rw [if_pos rfl] at hx
    refine ⟨by omega,fun i hi => ?_⟩
    have ht := h i hi
    unfold prev
    split_ifs at * <;> omega
  · rintro ⟨hx,h⟩ i hi
    have ht := h i hi
    unfold prev at ht
    by_cases he : i=x.1
    · subst i; simp at ht ⊢; omega
    · simpa [he,Ne.symm he] using ht

lemma event_step (hS : ∀ i ∈ S, 2*i<T) (hs : x.1 ∈ S)
    (hr : ∀ y ∈ l, x.1+y.1 ≥ T ↔ 2*y.1 ≥ T) (hp : p ∈ validInsertions T x l)
    (k : ℕ → ℕ) :
    event T S k p = if hit T x l p then
      (if k x.1=0 then 0 else event T S (prev k x.1) l) else event T S k l := by
  unfold event
  by_cases h : hit T x l p
  · rw [if_pos h]
    have hh (i) (hi : i ∈ S) := pair_delta (hS i hi) hr hp
    have he : (∀ i ∈ S, score T i p = k i) ↔
        (k x.1 ≠ 0 ∧ ∀ i ∈ S, score T i l = prev k x.1 i) := by
      rw [← change_event hs]
      exact forall_congr' fun i => forall_congr' fun hi => by simp [hh i hi,h]
    by_cases hz : k x.1=0 <;> simp [he,hz]
  · have he : (∀ i ∈ S, score T i p = k i) ↔ (∀ i ∈ S, score T i l = k i) :=
      forall_congr' fun i => forall_congr' fun hi => by simp [pair_delta (hS i hi) hr hp,h]
    simp [he,h]

lemma event_same (hS : ∀ i ∈ S, 2*i<T) (hs : x.1 ∉ S)
    (hr : ∀ y ∈ l, x.1+y.1 ≥ T ↔ 2*y.1 ≥ T) (hp : p ∈ validInsertions T x l)
    (k : ℕ → ℕ) : event T S k p = event T S k l := by
  have he : (∀ i ∈ S, score T i p = k i) ↔ (∀ i ∈ S, score T i l = k i) :=
    forall_congr' fun i => forall_congr' fun hi => by
      have hn : x.1 ≠ i := by rintro rfl; contradiction
      simp [pair_delta (hS i hi) hr hp,hn]
  simp [event,he]

end
end ComplementPairs
#print axioms ComplementPairs.event_step
#print axioms ComplementPairs.event_same
