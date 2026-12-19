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

lemma properties {A : Finset ℕ} {n : ℕ} (ha : A ∈ nonemptySets n) :
    (code A).1 + (code A).2.sum < n ∧ (code A).2.length < n ∧
    (code A).2 ∈ layer (code A).2.length (code A).2.sum := by
  classical
  obtain ⟨hA,hne⟩ := mem_filter.mp ha
  have hs := code_spec hne
  obtain ⟨hb,hc⟩ := mem_filter.mp hA
  have ht := mem_powerset.mp hb
  have hx : (code A).1 + (code A).2.sum ∈ sorted A := by
    rw [← hs.2]
    exact List.mem_of_getLast? (last_point _ _)
  have he : (code A).2.length + 1 = A.card := by
    rw [← length_points (code A).1 (code A).2,hs.2,sorted,length_sort]
  have hle := card_le_card ht
  rw [card_range] at hle
  refine ⟨mem_range.mp (ht ((mem_sort (· ≤ ·)).mp hx)),by omega,
    mem_layer.mpr ⟨⟨hs.1,rfl,fun d => ?_⟩,rfl⟩⟩
  rw [← distances (code A).1,hs.2]
  exact hc d

lemma fiber (n a m D : ℕ) :
    ((nonemptySets n).filter (fun A => index A = (a,m,D))).card =
    if a+D < n then N m D else 0 := by
  classical
  split
  next h =>
    rw [size,eq_comm]
    apply card_bij' (fun g _ => build a g) (fun A _ => (code A).2)
    · intro g hg
      obtain ⟨⟨hp,hl,hv⟩,hs⟩ := mem_layer.mp hg
      have he := sorted_build a hp
      have hn : (build a g).Nonempty := ⟨a,by simp [build,points]⟩
      have hc := (code_spec hn).2.trans he
      have ha := (List.cons.inj hc).1
      have hw := Marks.unique _ _ hc
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,hn⟩,?_⟩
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
      exact (properties ha).2.2
    · intro g hg
      exact Marks.unique _ _ ((code_spec (show (build a g).Nonempty from
        ⟨a,by simp [build,points]⟩)).2.trans (sorted_build a (mem_layer.mp hg).1.1))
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
    exact h (by rw [← hb.1,← hb.2.2]; exact (properties ha).1)

end LMTransfer
#print axioms LMTransfer.fiber
