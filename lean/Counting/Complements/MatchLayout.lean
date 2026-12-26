import Counting.Complements.MatchApplication

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open Adjacency Greedy ComplementPairs.Stage.Threshold
namespace Cut

abbrev Word := List ℕ

def late (T i x : ℕ) := i ≤ x ∧ x+i ≤ T
def room (T i a b : ℕ) : Prop := T < a+i ∧ T < b+i
instance (T i a b : ℕ) : Decidable (room T i a b) := by unfold room; infer_instance

variable {T i a b : ℕ} {A w : Word} {C : List Word}

def chunk (T i : ℕ) (L : Word) := (∀ x ∈ L, late T i x) ∧ AdjOk T L

inductive Layout (T i : ℕ) : ℕ → Word → List Word → Word → Prop
  | nil (a) : Layout T i a [] [] []
  | gap {a b : ℕ} {A L w : Word} {C : List Word}
      (hb : ¬late T i b) (hr : room T i a b) (hl : chunk T i L)
      (ht : Layout T i b A C w) :
      Layout T i a (b::A) (L::C) (L ++ b::w)
  | shut {a b : ℕ} {A w : Word} {C : List Word}
      (hb : ¬late T i b) (hr : ¬room T i a b) (hab : T ≤ a+b)
      (ht : Layout T i b A C w) :
      Layout T i a (b::A) C (b::w)

lemma split_run (T i : ℕ) (u : Word) :
    ∃ L b r, u ++ [T+2] = L ++ b::r ∧ (∀ x ∈ L, late T i x) ∧ ¬late T i b ∧
      (r = [] ∨ ∃ v : Word, r = v ++ [T+2]) := by
  induction u with
  | nil => exact ⟨[],T+2,[],rfl,by simp,by unfold late; omega,Or.inl rfl⟩
  | cons x u ih =>
    by_cases h : late T i x
    · obtain ⟨L,b,r,he,hl,hb,ht⟩ := ih
      exact ⟨x::L,b,r,by simp [he],by simpa using And.intro h hl,hb,ht⟩
    · exact ⟨[],x,u++[T+2],rfl,by simp,h,Or.inr ⟨u,rfl⟩⟩

lemma run_data {L : Word} (hb : ¬late T i b) (hl : ∀ x ∈ L, late T i x)
    (h : AdjOk T (L ++ b::w)) :
    AdjOk T (b::w) ∧ AdjOk T L ∧ (L = [] ∨ T < b+i) := by
  induction L with
  | nil => exact ⟨h,by simp [AdjOk],Or.inl rfl⟩
  | cons x L ih =>
    have hx := hl x (by simp)
    cases L with
    | nil =>
      have h1 := h.1
      unfold late at *
      exact ⟨h.2,by simp [AdjOk],Or.inr (by omega)⟩
    | cons y L =>
      obtain ⟨hw,hL,hb'⟩ := ih (fun v hv => hl v (by simp [hv])) h.2
      exact ⟨hw,⟨h.1,hL⟩,Or.inr (hb'.resolve_left (by simp))⟩

lemma parse {a : ℕ} (ha : ¬late T i a) (u : Word) (h : AdjOk T (a::(u++[T+2]))) :
    ∃ A C, Layout T i a A C (u++[T+2]) := by
  obtain ⟨L,b,r,he,hl,hb,ht⟩ := split_run T i u
  rw [he] at h ⊢
  have h0 : AdjOk T (L ++ b::r) := by cases L <;> exact h.2
  obtain ⟨hr,hL,hb'⟩ := run_data hb hl h0
  have ex : ∃ A C, Layout T i b A C r := by
    rcases ht with rfl | ⟨v,rfl⟩
    · exact ⟨[],[],.nil _⟩
    · exact parse hb v hr
  obtain ⟨A,C,hc⟩ := ex
  by_cases hg : room T i a b
  · exact ⟨_,_,.gap hb hg ⟨hl,hL⟩ hc⟩
  cases L with
  | nil => exact ⟨_,_,.shut hb hg h.1 hc⟩
  | cons x L =>
    have hx := hl x (by simp)
    have h1 := h.1
    have h2 := hb'.resolve_left (by simp)
    unfold room at hg
    unfold late at ha hx
    omega
termination_by u.length
decreasing_by
  have := congrArg List.length he
  simp only [List.length_append,List.length_cons,List.length_nil] at this
  omega

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.parse
