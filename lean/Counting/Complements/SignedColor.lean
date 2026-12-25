import Counting.Complements.SignedCover
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace SignedCover
open Equiv Equiv.Perm Finset
variable {α : Type} [Fintype α] [DecidableEq α]

def Stable (p : Perm α) (S : Finset α) := ∀ x, x ∈ S ↔ p x ∈ S

def part (p : Perm α) (S : Finset α) (h : Stable p S) : Perm α :=
  ofSubtype (p.subtypePerm (p := fun x => x ∈ S) h)

omit [Fintype α] in
lemma part_in (p : Perm α) {S : Finset α} (h : Stable p S) {x : α} (hx : x ∈ S) :
    part p S h x = p x := by
  unfold part
  rw [ofSubtype_apply_of_mem _ hx]
  rfl

omit [Fintype α] in
lemma part_out (p : Perm α) {S : Finset α} (h : Stable p S) {x : α} (hx : x ∉ S) :
    part p S h x = x := ofSubtype_apply_of_not_mem _ hx

lemma part_support {p : Perm α} (free : ∀ x, p x ≠ x) {S : Finset α} (h : Stable p S) :
    (part p S h).support = S := by
  ext x
  rw [mem_support]
  by_cases hx : x ∈ S
  · simpa [part_in p h hx, hx] using free x
  · simp [part_out p h hx, hx]

lemma factors_weight (q : Perm α) : (∏ c ∈ q.cycleFactorsFinset, weight c) = weight q := by
  rw [prod_congr (g := fun _ => (-1 : ℤ)) rfl
    (fun c hc => cycle_weight (mem_cycleFactorsFinset_iff.mp hc).1), prod_const]
  unfold weight
  rw [sign_of_cycleType, sum_cycleType, cycleType_def, Multiset.card_map,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, pow_add, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul]
  norm_num

open scoped Classical in
lemma select_cycles (p : Perm α) (r : α) {s : Finset (Perm α)}
    (hs : s ∈ (p.cycleFactorsFinset.erase (p.cycleOf r)).powerset) :
    ∃ S : Finset α, r ∉ S ∧ ∃ h : Stable p S, (part p S h).cycleFactorsFinset = s := by
  classical
  have sub : s ⊆ p.cycleFactorsFinset := (mem_powerset.mp hs).trans (erase_subset _ _)
  have d := p.cycleFactorsFinset_pairwise_disjoint.mono (show (s : Set _) ⊆ _ from sub)
  let q := s.noncommProd id (d.mono' fun _ _ => Equiv.Perm.Disjoint.commute)
  have eq : q.cycleFactorsFinset = s := cycleFactorsFinset_eq_finset.mpr
    ⟨fun c hc => (mem_cycleFactorsFinset_iff.mp (sub hc)).1, d, rfl⟩
  have same (x : α) (hx : x ∈ q.support) : q x = p x := by
    obtain ⟨c,hc,hx⟩ := mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hx
    exact ((mem_cycleFactorsFinset_iff.mp hc).2 _ hx).symm.trans
      ((mem_cycleFactorsFinset_iff.mp (sub (eq ▸ hc))).2 _ hx)
  have h : Stable p q.support := by
    intro x
    constructor
    · intro hx
      rw [← same x hx, apply_mem_support]
      exact hx
    · intro hx
      have hy := apply_mem_support.mp (show q (q.symm (p x)) ∈ q.support by rw [apply_symm_apply]; exact hx)
      have e := same _ hy
      rw [apply_symm_apply] at e
      rwa [← p.injective e] at hy
  refine ⟨q.support, ?_, h, ?_⟩
  · intro hr
    obtain ⟨c,hc,hx⟩ := mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hr
    rw [eq] at hc
    exact (mem_erase.mp (mem_powerset.mp hs hc)).1 (cycle_is_cycleOf hx (sub hc))
  · have e : part p q.support h = q := by
      ext x
      by_cases hx : x ∈ q.support
      · exact (part_in p h hx).trans (same x hx).symm
      · exact (part_out p h hx).trans (not_mem_support.mp hx).symm
    rw [e,eq]

open scoped Classical in
noncomputable def colorWeight (p : Perm α) (S : Finset α) : ℤ :=
  if h : Stable p S then (-1 : ℤ)^S.card * ((part p S h).sign : ℤ) else 0

open scoped Classical in
theorem colors (p : Perm α) (r : α) (free : ∀ x, p x ≠ x) :
    (∑ S ∈ univ.filter (fun S : Finset α => r ∉ S), colorWeight p S) =
    ∑ s ∈ (p.cycleFactorsFinset.erase (p.cycleOf r)).powerset, ∏ c ∈ s, weight c := by
  classical
  let sets := univ.filter (fun S : Finset α => r ∉ S)
  have st {S : Finset α} (hs : S ∈ sets.filter (Stable p)) := (mem_filter.mp hs).2
  refine Eq.trans (sum_subset (filter_subset (Stable p) sets) ?_).symm ?_
  · intro S hs hn
    exact dif_neg (fun h => hn (mem_filter.mpr ⟨hs,h⟩))
  refine sum_bij (fun S hs => (part p S (st hs)).cycleFactorsFinset) ?_ ?_ ?_ ?_
  · intro S hs
    apply mem_powerset.mpr
    intro c hc
    have sub := mem_cycleFactorsFinset_support_le hc
    rw [part_support free (st hs)] at sub
    refine mem_erase.mpr ⟨?_, mem_cycleFactorsFinset_iff.mpr
      ⟨(mem_cycleFactorsFinset_iff.mp hc).1, fun x hx =>
        ((mem_cycleFactorsFinset_iff.mp hc).2 x hx).trans (part_in p (st hs) (sub hx))⟩⟩
    intro e
    subst c
    exact (mem_filter.mp (mem_filter.mp hs).1).2 (sub (mem_support.mpr
      (by rw [cycleOf_apply_self]; exact free r)))
  · intro S hs T ht e
    simpa only [part_support free] using congrArg support (cycleFactorsFinset_injective e)
  · intro s hs
    obtain ⟨S,hr,h,e⟩ := select_cycles p r hs
    exact ⟨S,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,h⟩,e⟩
  · intro S hs
    rw [factors_weight, colorWeight, dif_pos (st hs), weight, part_support free]

end SignedCover
#print axioms SignedCover.colors
