import Counting.Relative.JointInterval
import Counting.Relative.JointCache

namespace RulerInterval.Relative.Joint
open Greedy Finset LMTransfer
variable {K m b : ℕ} {D : Finset ℕ}

def Live (K m : ℕ) (D : Finset ℕ) := {s : LMTransfer.State //
  ∃ g : List ℕ, (∀ y ∈ g, 0 < y) ∧ legalTo (64*K) g ∧
    g.length ≤ m ∧ thinState K m D g = s}

/-- A common overestimate of the projected calls in both recursions.
Dropping the span budget and the early exit can only add paths. -/
inductive Reach (K m : ℕ) (D : Finset ℕ) : ℕ → LMTransfer.State → Prop
  | start : Reach K m D 0 (thinState K m D [])
  | push {n x : ℕ} {s : LMTransfer.State} (prev : Reach K m D n s)
      (hn : n < m) (hx : 0 < x) :
      Reach K m D (n+1) (mask K D (LMTransfer.step (64*K+m) x s))

theorem reach_iff {n : ℕ} {s : LMTransfer.State} :
    Reach K m D n s ↔ n ≤ m ∧ ∃ g : List ℕ, (∀ y ∈ g, 0 < y) ∧
      g.length = n ∧ thinState K m D g = s := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨Nat.zero_le _,[],by simp,rfl,rfl⟩
    | @push n x s _ hn hx ih =>
      obtain ⟨_,g,hp,hl,rfl⟩ := ih
      have h : ∀ y ∈ x::g, 0 < y := List.forall_mem_cons.mpr ⟨hx,hp⟩
      exact ⟨hn,x::g,h,by simp [hl],(project_step h).symm⟩
  · rintro ⟨hn,g,hp,rfl,rfl⟩
    induction g with
    | nil => exact .start
    | cons x g ih =>
      rw [← project_step hp]
      obtain ⟨hx,hg⟩ := List.forall_mem_cons.mp hp
      exact .push (ih hg (Nat.le_of_succ_le hn)) hn hx

theorem reach_live {n : ℕ} {s : LMTransfer.State} (h : Reach K m D n s)
    (hf : LMTransfer.fits (64*K) s) : ∃ t : Live K m D, t.val = s := by
  obtain ⟨hn,g,hp,rfl,rfl⟩ := reach_iff.mp h
  rw [project_fit,fits_to] at hf
  exact ⟨⟨_,g,hp,hf,hn,rfl⟩,rfl⟩

theorem live_next (s : Live K m D) (x : ℕ) (hx : 0 < x)
    (hr : ∃ g : List ℕ, (∀ y ∈ g, 0 < y) ∧ g.length < m ∧ thinState K m D g = s.val)
    (hf : LMTransfer.fits (64*K) (mask K D (LMTransfer.step (64*K+m) x s.val))) :
    ∃ t : Live K m D, t.val = mask K D (LMTransfer.step (64*K+m) x s.val) := by
  obtain ⟨g,hp,hl,he⟩ := hr
  have hp' : ∀ y ∈ x::g, 0 < y := List.forall_mem_cons.mpr ⟨hx,hp⟩
  rw [← he,project_step hp',project_fit,fits_to] at hf
  exact ⟨⟨_,x::g,hp',hf,hl,rfl⟩,by dsimp; rw [← he,project_step hp']⟩

def capSize (K m b : ℕ) := (64*K+m+1+b+b^3)/b
def fronts (K m b : ℕ) :=
  (range (capSize K m b+1)).biUnion fun i => (range (64*K+m+1)).powersetCard i
def fields (K : ℕ) (D : Finset ℕ) := range (64*K+1) ∪ D

lemma live_front (hb : 0 < b) (hu : b ≤ 64*K) (s : Live K m D) :
    s.val.front ∈ fronts K m b := by
  obtain ⟨g,hp,hv,_,he⟩ := s.property
  rw [← he]
  refine mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le ?_),mem_powersetCard.mpr ⟨?_,rfl⟩⟩
  · rw [capSize,Nat.le_div_iff_mul_le hb,mul_comm]
    exact front_bound hp hv hu D
  · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hx).2)

lemma live_used (s : Live K m D) (d : ℕ) : s.val.used d ≤ m := by
  obtain ⟨g,hp,_,hl,he⟩ := s.property
  rw [← he]
  simp only [thinState,mask,state]
  split_ifs <;> first | exact (short_bound hp d).trans hl | omega

def store (hb : 0 < b) (hu : b ≤ 64*K) (s : Live K m D) :
    ↥(fronts K m b) × (↥(fields K D) → Fin (m+1)) :=
  (⟨s.val.front,live_front hb hu s⟩,fun i => ⟨s.val.used i.val,Nat.lt_succ_of_le (live_used s _)⟩)

lemma empty_field (s : Live K m D) {d : ℕ} (h : d ∉ fields K D) : s.val.used d = 0 := by
  obtain ⟨g,_,_,_,he⟩ := s.property
  simp only [fields,mem_union,mem_range,Nat.lt_succ_iff] at h
  rw [← he]
  exact if_neg h

theorem store_injective (hb : 0 < b) (hu : b ≤ 64*K) :
    Function.Injective (store (m:=m) (D:=D) hb hu) := by
  intro s t e
  have hf : s.val.front = t.val.front := congrArg (fun p => p.1.val) e
  have hc : s.val.used = t.val.used := by
    funext d
    by_cases h : d ∈ fields K D
    · exact congrArg (fun p => (p.2 ⟨d,h⟩).val) e
    rw [empty_field s h,empty_field t h]
  apply Subtype.ext
  exact (show ∀ x y : LMTransfer.State, x.front = y.front → x.used = y.used → x = y by
    rintro ⟨_,_⟩ ⟨_,_⟩ rfl rfl; rfl) _ _ hf hc

theorem live_bound (hb : 0 < b) (hu : b ≤ 64*K) :
    Nat.card (Live K m D) ≤ (capSize K m b+1)*(64*K+m+1)^(capSize K m b) *
      (m+1)^(64*K+1+D.card) := by
  letI := Fintype.ofInjective _ (store_injective (m:=m) (D:=D) hb hu)
  rw [Nat.card_eq_fintype_card]
  apply (Fintype.card_le_of_injective _ (store_injective hb hu)).trans
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  apply Nat.mul_le_mul
  · apply card_biUnion_le.trans
    trans ∑ _i ∈ range (capSize K m b+1), (64*K+m+1)^(capSize K m b)
    swap
    · rw [sum_const,smul_eq_mul,card_range]
    refine sum_le_sum fun i hi => ?_
    rw [card_powersetCard,card_range]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.le_of_lt_succ (mem_range.mp hi)))
  · refine Nat.pow_le_pow_right (by omega) ?_
    exact (card_union_le _ _).trans (by rw [card_range])

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.live_next
#print axioms RulerInterval.Relative.Joint.live_bound
#print axioms RulerInterval.Relative.Joint.reach_iff
#print axioms RulerInterval.Relative.Joint.reach_live
