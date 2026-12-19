import Counting.Exact.ShortTree
namespace LMTransfer
open Greedy ExactRuler Finset

def legal (g : List ℕ) := ∀ d, (segSums g).count d ≤ lmCap d

def legalTo (m : ℕ) (g : List ℕ) := ∀ d ≤ m, (segSums g).count d ≤ lmCap d

lemma fits_to (m : ℕ) (g : List ℕ) : fits m (state m g) ↔ legalTo m g := by
  simp only [fits,mem_range,Nat.lt_succ_iff,state,lmCap,legalTo]
  constructor <;> intro h d hd <;> simpa [hd] using h d hd

lemma suffix_to {m : ℕ} {l g : List ℕ} (h : legalTo m (l ++ g)) : legalTo m g := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    apply ih
    intro d hd
    specialize h d hd
    rw [List.cons_append,segSums,List.count_append] at h
    omega

theorem mem_words_to {m r D : ℕ} {g : List ℕ}
    (hp : ∀ x ∈ g, 0 < x) (l : List ℕ) :
    l ∈ words m r D (state m g) ↔
    l.length = r ∧ l.sum = D ∧ (∀ x ∈ l, 0 < x) ∧ legalTo m (l.reverse ++ g) := by
  induction r generalizing D g l with
  | zero =>
    have hf := fits_to m g
    rw [words]
    cases l with
    | nil => split <;> simp_all [eq_comm]
    | cons x l => split <;> simp
  | succ r ih =>
    rw [words]
    split
    next h =>
      cases l with
      | nil => simp
      | cons x l =>
        rw [mem_biUnion]
        simp only [mem_image,List.cons.injEq,exists_eq_right_right,
          List.length_cons,Nat.succ.injEq,List.sum_cons,List.reverse_cons,
          List.append_assoc,List.singleton_append,List.forall_mem_cons]
        constructor
        · rintro ⟨hy,hl'⟩
          obtain ⟨hy1,hy2⟩ := mem_Icc.mp hy
          have hp' : ∀ z ∈ x::g, 0 < z := List.forall_mem_cons.mpr ⟨hy1,hp⟩
          rw [transition m hp'] at hl'
          obtain ⟨ha,hb,hc,hd⟩ := (ih hp' _).mp hl'
          exact ⟨ha,by omega,⟨hy1,hc⟩,hd⟩
        · rintro ⟨ha,hb,⟨hx,hc⟩,hd⟩
          refine ⟨mem_Icc.mpr ⟨hx,by omega⟩,?_⟩
          have hp' : ∀ z ∈ x::g, 0 < z := List.forall_mem_cons.mpr ⟨hx,hp⟩
          rw [transition m hp']
          exact (ih hp' _).mpr
            ⟨ha,by omega,hc,hd⟩
    next h =>
      rw [iff_false_intro (show l ∉ (∅ : Finset (List ℕ)) by simp),false_iff]
      exact fun ha => h ((fits_to m g).mpr (suffix_to ha.2.2.2))

theorem mem_words {m r D : ℕ} {g : List ℕ}
    (hp : ∀ x ∈ g, 0 < x) (hl : g.length + r = m) (l : List ℕ) :
    l ∈ words m r D (state m g) ↔
    l.length = r ∧ l.sum = D ∧ (∀ x ∈ l, 0 < x) ∧ legal (l.reverse ++ g) := by
  rw [mem_words_to hp]
  have hp' (h : ∀ x ∈ l, 0 < x) : ∀ x ∈ l.reverse ++ g, 0 < x := by
    simp only [List.mem_append,List.mem_reverse]
    exact fun x hx => hx.elim (h x) (hp x)
  refine and_congr_right fun he => and_congr_right fun _ => and_congr_right fun h => ?_
  exact (fits_to _ _).symm.trans (fits_iff (hp' h) (by simp [he,← hl,add_comm]))

end LMTransfer
#print axioms LMTransfer.mem_words_to
#print axioms LMTransfer.mem_words
