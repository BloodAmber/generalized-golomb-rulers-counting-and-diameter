import Counting.Relative.JointCell
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace RulerInterval.Relative.Joint
open Finset RulerGrid

def sep (t u : ℕ) := t-u+(u-t)
def corr (A : Finset ℕ) (d : ℕ) := if d = 0 then A.card else pairs A d

lemma offset_count (A : Finset ℕ) (t u : ℕ) :
    cross A (· + t) (· + u) = (corr A (sep t u) : ℝ) := by
  rcases lt_trichotomy t u with h|h|h
  · rw [cross,sum_comm,corr,if_neg (by unfold sep; omega),← energy_count,energy]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold sep
    split_ifs <;> first | rfl | omega
  · subst u
    simp [sep,corr,cross]
  · rw [cross,corr,if_neg (by unfold sep; omega),← energy_count,energy]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold sep
    split_ifs <;> first | rfl | omega

def testSum (T : Finset ℕ) (a : ℕ) (f : ℕ → ℕ) :=
  ∑ t ∈ T, ∑ u ∈ T, f (sep (t+a) u)

lemma test_eq (A T : Finset ℕ) (a : ℕ) :
    (testSum T a (corr A):ℝ) =
      cross (T ×ˢ A) (fun p => p.2 + p.1 + a) (fun p => p.2 + p.1) := by
  simp only [testSum,Nat.cast_sum,← offset_count,cross,sum_product,add_assoc]
  exact sum_congr rfl fun t _ => sum_comm

theorem test_shift (A T : Finset ℕ) (a : ℕ) :
    testSum T a (corr A) ≤ testSum T 0 (corr A) := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [test_eq,test_eq]
  simp only [add_zero]
  exact cross_shift (T ×ˢ A) (fun p => p.2 + p.1) a

def violations (F : Finset ℕ) (τ : ℕ → ℕ) (A : Finset ℕ) :=
  F.filter fun d => τ d ≤ corr A d

def charge (D : Finset ℕ) (τ : ℕ → ℕ) (d : ℕ) := if d ∈ D then τ d else 0

def allowed (F : Finset ℕ) (τ : ℕ → ℕ) (P : Finset (Finset ℕ × ℕ × ℕ)) :=
  F.powerset.filter fun D => ∀ p ∈ P, testSum p.1 p.2.1 (charge D τ) ≤ p.2.2

variable {F A D : Finset ℕ} {τ : ℕ → ℕ} {P : Finset (Finset ℕ × ℕ × ℕ)}

lemma allowed_subset (h : ∀ p ∈ P, testSum p.1 0 (corr A) ≤ p.2.2)
    (hd : D ⊆ violations F τ A) : D ∈ allowed F τ P := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (hd.trans (filter_subset _ _)),fun p hp => ?_⟩
  refine le_trans ?_ ((test_shift A p.1 p.2.1).trans (h p hp))
  refine sum_le_sum fun t _ => sum_le_sum fun u _ => ?_
  unfold charge
  split
  · next hx => exact (mem_filter.mp (hd hx)).2
  · exact Nat.zero_le _

variable {R : Type} [CommRing R]

theorem profile (X : Finset (Finset ℕ)) (w : Finset ℕ → R) (z : ℕ → R)
    (h : ∀ A ∈ X, ∀ p ∈ P, testSum p.1 0 (corr A) ≤ p.2.2) :
    (∑ A ∈ X, w A * ∏ d ∈ violations F τ A, z d) =
    ∑ D ∈ allowed F τ P, (∑ A ∈ X with D ⊆ violations F τ A, w A) *
      ∏ d ∈ D, (z d - 1) := by
  simp only [sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := allowed F τ P)]
  refine sum_congr rfl fun A ha => ?_
  have he : (allowed F τ P).filter (fun D => D ⊆ violations F τ A) =
      (violations F τ A).powerset := by
    ext D
    rw [mem_filter,mem_powerset]
    exact ⟨And.right,fun hd => ⟨allowed_subset (h A ha) hd,hd⟩⟩
  rw [← sum_filter,he,← mul_sum,← prod_one_add]
  simp

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.test_shift
#print axioms RulerInterval.Relative.Joint.allowed_subset
#print axioms RulerInterval.Relative.Joint.profile
