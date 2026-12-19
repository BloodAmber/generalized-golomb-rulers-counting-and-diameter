import Counting.Exact.ShortSpan
namespace LMTransfer
open Finset Marks Greedy RulerInterval

def build (a : ℕ) (g : List ℕ) := (points a g).toFinset

lemma sorted_build (a : ℕ) {g : List ℕ} (hp : ∀ x ∈ g, 0 < x) :
    sorted (build a g) = points a g := by
  have h := ordered a g hp
  exact (List.toFinset_sort _ (h.imp (fun h => ne_of_lt h))).mpr (h.imp (fun h => le_of_lt h))

lemma build_le (a : ℕ) (g : List ℕ) : ∀ x ∈ points a g, x ≤ a+g.sum := by
  induction g generalizing a with
  | nil => simp [points,prefixSums]
  | cons y g ih =>
    rw [Marks.step,List.sum_cons,← add_assoc]
    exact List.forall_mem_cons.mpr ⟨by omega,ih _⟩

noncomputable def index (A : Finset ℕ) : ℕ × ℕ × ℕ :=
  ((code A).1,(code A).2.length,(code A).2.sum)

open scoped Classical in
noncomputable def nonemptySets (n : ℕ) := (sets n lmCap).filter Finset.Nonempty

section
open scoped Classical
variable {n : ℕ} {B : Finset (Finset ℕ)} {P : List ℕ → Prop}
  {L : ℕ → ℕ → Finset (List ℕ)}
  (hB : ∀ A, A ∈ B ↔ A ⊆ range n ∧ P (differences (sorted A)))
  (hL : ∀ g m D, g ∈ L m D ↔ (∀ x ∈ g, 0 < x) ∧ g.length = m ∧
    P (segSums g) ∧ g.sum = D)
include hB hL

lemma propertiesFor {A : Finset ℕ} (ha : A ∈ B.filter Finset.Nonempty) :
    (code A).1 + (code A).2.sum < n ∧ (code A).2.length < n ∧
    (code A).2 ∈ L (code A).2.length (code A).2.sum := by
  classical
  obtain ⟨hA,hne⟩ := mem_filter.mp ha
  have hs := code_spec hne
  obtain ⟨ht,hc⟩ := hB A |>.mp hA
  have hx : (code A).1 + (code A).2.sum ∈ sorted A := by
    rw [← hs.2]
    exact List.mem_of_getLast? (last_point _ _)
  have he : (code A).2.length + 1 = A.card := by
    rw [← length_points (code A).1 (code A).2,hs.2,sorted,length_sort]
  have hle := card_le_card ht
  rw [card_range] at hle
  refine ⟨mem_range.mp (ht ((mem_sort (· ≤ ·)).mp hx)),by omega,
    (hL _ _ _).mpr ⟨hs.1,rfl,?_,rfl⟩⟩
  rw [← distances (code A).1,hs.2]
  exact hc

lemma fiberFor (a m D : ℕ) :
    ((B.filter Finset.Nonempty).filter (fun A => index A = (a,m,D))).card =
    if a+D < n then (L m D).card else 0 := by
  classical
  split
  next h =>
    rw [eq_comm]
    apply card_bij' (fun g _ => build a g) (fun A _ => (code A).2)
    · intro g hg
      obtain ⟨hp,hl,hv,hs⟩ := (hL _ _ _).mp hg
      have he := sorted_build a hp
      have hn : (build a g).Nonempty := ⟨a,by simp [build,points]⟩
      have hc := (code_spec hn).2.trans he
      have ha := (List.cons.inj hc).1
      have hw := Marks.unique _ _ hc
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨(hB _).mpr ⟨?_,?_⟩,hn⟩,?_⟩
      · intro x hx
        have := build_le a g x (List.mem_toFinset.mp hx)
        exact mem_range.mpr (by omega)
      · rw [he,distances]
        exact hv
      · simp [index,ha,hw,hl,hs]
    · intro A hA
      obtain ⟨ha,hb⟩ := mem_filter.mp hA
      rw [index,Prod.mk.injEq,Prod.mk.injEq] at hb
      rw [← hb.2.1,← hb.2.2]
      exact (propertiesFor hB hL ha).2.2
    · intro g hg
      exact Marks.unique _ _ ((code_spec (show (build a g).Nonempty from
        ⟨a,by simp [build,points]⟩)).2.trans (sorted_build a ((hL _ _ _).mp hg).1))
    · intro A hA
      obtain ⟨ha,hb⟩ := mem_filter.mp hA
      rw [index,Prod.mk.injEq] at hb
      rw [build,← hb.1,(code_spec (mem_filter.mp ha).2).2,sorted]
      simp
  next h =>
    apply card_eq_zero.mpr
    ext A
    rw [iff_false_intro (show A ∉ (∅ : Finset (Finset ℕ)) by simp),iff_false]
    intro hA
    obtain ⟨ha,hb⟩ := mem_filter.mp hA
    rw [index,Prod.mk.injEq,Prod.mk.injEq] at hb
    exact h (by rw [← hb.1,← hb.2.2]; exact (propertiesFor hB hL ha).1)

end

lemma full_spec (n : ℕ) (A : Finset ℕ) :
    A ∈ sets n lmCap ↔ A ⊆ range n ∧ (fun l : List ℕ => ∀ d, l.count d ≤ lmCap d)
      (differences (sorted A)) := by classical rw [sets,mem_filter,mem_powerset]

lemma full_words (g : List ℕ) (m D : ℕ) :
    g ∈ layer m D ↔ (∀ x ∈ g, 0 < x) ∧ g.length = m ∧
    (∀ d, (segSums g).count d ≤ lmCap d) ∧ g.sum = D := by
  rw [mem_layer, ExactRuler.Valid]
  tauto

lemma fiber (n a m D : ℕ) :
    ((nonemptySets n).filter (fun A => index A = (a,m,D))).card =
    if a+D < n then N m D else 0 := by
  rw [size]
  exact fiberFor (P := fun l => ∀ d, l.count d ≤ lmCap d) (full_spec n) full_words a m D

end LMTransfer
#print axioms LMTransfer.fiber
