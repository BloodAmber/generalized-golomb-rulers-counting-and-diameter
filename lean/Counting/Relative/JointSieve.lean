import Counting.Relative.JointTail
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

noncomputable section
namespace RulerInterval.Relative.Joint
open Finset
open scoped Classical

def coeff (K : ℕ) (S : Finset ℕ) : ℝ := if S.card < K then (-1)^S.card else 0

lemma point_error (K : ℕ) (hk : 0 < K) (B : Finset ℕ) :
    |(∑ S ∈ B.powerset, coeff K S) - (if B = ∅ then 1 else 0)| ≤
      ((B.powersetCard K).card : ℝ) := by
  induction B using Finset.induction_on with
  | empty => simp [coeff,hk]
  | @insert a B ha _ =>
    rw [if_neg (insert_nonempty a B).ne_empty,sub_zero,sum_powerset_insert ha,← sum_add_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    trans ∑ S ∈ B.powerset, if S.card+1 = K then (1:ℝ) else 0
    · refine sum_le_sum fun S hs => ?_
      have hn : a ∉ S := fun h => ha (mem_powerset.mp hs h)
      simp only [coeff,card_insert_of_not_mem hn,pow_succ]
      split_ifs <;> first | omega | simp [abs_pow]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn (insert a) ?_ ?_
    · intro S hs
      obtain ⟨h,e⟩ := mem_filter.mp hs
      have hn : a ∉ S := fun hh => ha (mem_powerset.mp h hh)
      exact mem_powersetCard.mpr ⟨insert_subset_insert a (mem_powerset.mp h),
        (card_insert_of_not_mem hn).trans e⟩
    · intro S hs T ht e
      have hn : a ∉ S := fun h => ha (mem_powerset.mp (mem_filter.mp hs).1 h)
      have hm : a ∉ T := fun h => ha (mem_powerset.mp (mem_filter.mp ht).1 h)
      simpa [hn,hm] using congrArg (fun U : Finset ℕ => U.erase a) e

variable {α : Type}

def intersect (A : Finset α) (B : α → Finset ℕ) (D : Finset ℕ) :=
  A.filter fun g => D ⊆ B g

def sieve (K : ℕ) (A : Finset α) (B : α → Finset ℕ) (F : Finset ℕ) : ℝ :=
  ∑ D ∈ F.powerset.filter (fun D => D.card < K), (-1:ℝ)^D.card * (intersect A B D).card

theorem sieve_error (K : ℕ) (hk : 0 < K) (A : Finset α) (B : α → Finset ℕ)
    (F : Finset ℕ) (hs : ∀ g ∈ A, B g ⊆ F) :
    |sieve K A B F - ((A.filter fun g => B g = ∅).card : ℝ)| ≤
      ∑ D ∈ F.powersetCard K, ((intersect A B D).card : ℝ) := by
  have he (D : Finset ℕ) : ((intersect A B D).card : ℝ) =
      ∑ g ∈ A, if D ⊆ B g then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  have hl : sieve K A B F = ∑ g ∈ A, ∑ D ∈ (B g).powerset, coeff K D := by
    simp only [sieve,he,mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun g hg => ?_
    rw [← sum_filter]
    unfold coeff
    rw [← sum_filter]
    congr 1
    ext D
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (hs g hg),h.2⟩,h.1⟩⟩
  have hz : ((A.filter fun g => B g = ∅).card : ℝ) =
      ∑ g ∈ A, if B g = ∅ then (1:ℝ) else 0 := by simp
  rw [hl,hz,← sum_sub_distrib]
  simp only [he]
  rw [sum_comm (s:=F.powersetCard K)]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun g hg => (point_error K hk (B g)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  refine card_le_card fun D hd => ?_
  obtain ⟨h,e⟩ := mem_powersetCard.mp hd
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h.trans (hs g hg),e⟩,h⟩

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.sieve_error
