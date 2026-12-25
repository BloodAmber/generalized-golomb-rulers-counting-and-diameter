import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace SignedCover
open Equiv Equiv.Perm Finset
variable {α : Type} [Fintype α] [DecidableEq α]

def weight (p : Perm α) : ℤ := (-1 : ℤ)^p.support.card * (p.sign : ℤ)

lemma cycle_weight {p : Perm α} (hp : p.IsCycle) : weight p = -1 := by
  unfold weight
  rw [hp.sign]
  simp only [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one, mul_neg, ← pow_add,
    ← two_mul, pow_mul]
  norm_num

open scoped Classical in
theorem cancellation (p : Perm α) (root : α) (hr : p root ≠ root) :
    (∑ S ∈ (p.cycleFactorsFinset.erase (p.cycleOf root)).powerset,
      ∏ q ∈ S, weight q) = if p.IsCycle then 1 else 0 := by
  classical
  have hmem : p.cycleOf root ∈ p.cycleFactorsFinset :=
    cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hr)
  rw [← prod_one_add]
  split
  · next hp =>
      have he := hp.cycleFactorsFinset_eq_singleton
      rw [he,mem_singleton] at hmem
      simp [he,hmem]
  · next hp =>
      have hn : (p.cycleFactorsFinset.erase (p.cycleOf root)).Nonempty := by
        by_contra h
        have he := Finset.not_nonempty_iff_eq_empty.mp h
        have eq := insert_erase hmem
        rw [he,insert_empty_eq] at eq
        exact hp (cycleFactorsFinset_eq_singleton_iff.mp eq.symm).1
      obtain ⟨q,hq⟩ := hn
      apply prod_eq_zero hq
      rw [cycle_weight (mem_cycleFactorsFinset_iff.mp (mem_erase.mp hq).2).1]
      decide

end SignedCover
#print axioms SignedCover.cancellation
