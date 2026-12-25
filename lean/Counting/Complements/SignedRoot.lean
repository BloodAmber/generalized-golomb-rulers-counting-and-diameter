import Counting.Complements.SignedMatching
import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace SignedCover
open Equiv Equiv.Perm Finset
variable {α R : Type} [Fintype α] [DecidableEq α] [CommRing R]

def covers (α : Type) [Fintype α] [DecidableEq α] : Finset (Perm α) :=
  univ.filter fun p => ∀ x, p x ≠ x

lemma rooted {r : α} {v l : List α} (hn : (r::v).Nodup)
    (hall : ∀ a, a ∈ r::v) (hne : v ≠ []) (hl : l.Perm v) :
    (r::l).formPerm ∈ covers α ∧ (r::l).formPerm.IsCycle ∧
    (r::l).formPerm.toList r = r::l := by
  have hp := hl.cons r
  have hd := hp.nodup_iff.mpr hn
  have hlen : 2 ≤ (r::l).length := by
    rw [hp.length_eq, List.length_cons]
    have := List.length_pos_of_ne_nil hne
    omega
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,List.isCycle_formPerm hd hlen,
    toList_formPerm_nontrivial _ hlen hd⟩
  intro a
  rw [← mem_support,List.support_formPerm_of_nodup _ hd, List.mem_toFinset]
  · exact hp.mem_iff.mpr (hall a)
  · intro x he
    rw [he] at hlen
    simp at hlen

lemma unroot {r : α} {v : List α} (hn : (r::v).Nodup)
    (hall : ∀ a, a ∈ r::v) {p : Perm α} (hp : p ∈ covers α) (hc : p.IsCycle) :
    ∃ l, l.Perm v ∧ (r::l).formPerm = p := by
  have hf : ∀ x, p x ≠ x := (mem_filter.mp hp).2
  have hs : r ∈ p.support := mem_support.mpr (hf _)
  have hperm : (p.toList r).Perm (r::v) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _ _) hn).mpr
    intro x
    exact iff_of_true (mem_toList_iff.mpr ⟨hc.sameCycle (hf _) (hf _),hs⟩) (hall x)
  have he := formPerm_toList p r
  rw [hc.cycleOf_eq (hf r)] at he
  have hz : (p.toList r)[0]? = some r := by
    rw [List.getElem?_eq_getElem (length_toList_pos_of_mem_support _ _ hs),toList_getElem_zero p r hs]
  generalize p.toList r = w at *
  cases w with
  | nil => simp at hperm
  | cons x xs =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hz
    subst x
    exact ⟨xs,(List.perm_cons _).mp hperm,he⟩

open scoped Classical in
theorem order_sum {r : α} {v : List α} (hn : (r::v).Nodup)
    (hall : ∀ a, a ∈ r::v) (hne : v ≠ []) (w : Perm α → R) :
    (∑ p ∈ covers α, w p * ((∑ S ∈ (p.cycleFactorsFinset.erase (p.cycleOf r)).powerset,
      ∏ q ∈ S, weight q : ℤ) : R)) =
      ∑ l ∈ v.permutations.toFinset, w (r::l).formPerm := by
  classical
  rw [weighted r (covers α) (fun p hp => (mem_filter.mp hp).2)]
  symm
  apply sum_bij (fun l _ => (r::l).formPerm)
  · intro l hl
    have a := rooted hn hall hne (List.mem_permutations.mp (List.mem_toFinset.mp hl))
    exact mem_filter.mpr ⟨a.1,a.2.1⟩
  · intro l hl k hk he
    have a := rooted hn hall hne (List.mem_permutations.mp (List.mem_toFinset.mp hl))
    have b := rooted hn hall hne (List.mem_permutations.mp (List.mem_toFinset.mp hk))
    exact (List.cons.inj (a.2.2.symm.trans ((congrArg (fun p : Perm α => p.toList r) he).trans
      b.2.2))).2
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    obtain ⟨l,hl,he⟩ := unroot hn hall ha hb
    exact ⟨l,List.mem_toFinset.mpr (List.mem_permutations.mpr hl),he⟩
  · intros; rfl

end SignedCover
#print axioms SignedCover.order_sum
