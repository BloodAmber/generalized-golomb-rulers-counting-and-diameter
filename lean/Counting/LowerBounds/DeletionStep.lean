import Counting.LowerBounds.DeletionWeight

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}
variable {r M δ : ℝ} {S : Finset ℕ}

def potential (g : ℕ → ℕ) (r : ℝ) (S A : Finset ℕ) := ∑ d ∈ S, weight g r A d

lemma column (hr : 0 < r) (hd : r ≤ g d) :
    r/2*weight g r A d ≤ ∑ x ∈ A, (weight g r A d-weight g r (A.erase x) d) := by
  have hn (x : ℕ) : 0 ≤ weight g r A d-weight g r (A.erase x) d :=
    sub_nonneg.mpr (mono hr (erase_subset _ _) _ _)
  by_cases hh : g d < hits A d
  · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (starts_sub A d) (fun x _ _ => hn x))
    apply le_trans _ (sum_le_sum (fun x hx => decay hr hd hx))
    rw [sum_const,nsmul_eq_mul]
    have h : (g d:ℝ) ≤ hits A d := Nat.cast_le.mpr hh.le
    have hp := hr.trans_le hd
    apply le_trans _ (mul_le_mul_of_nonneg_right h
      (show 0 ≤ r/(g d:ℝ)/2*weight g r A d from mul_nonneg (by positivity) (nn _ _ _ _)))
    exact le_of_eq (by field_simp; ring)
  · rw [show weight g r A d = 0 by simp [weight,hh],mul_zero]
    exact sum_nonneg fun x _ => by simpa [weight,hh] using hn x

lemma step (hr : 0 < r) (hg : ∀ d ∈ S, r ≤ g d) (hm : 0 < M)
    (ha : (A.card:ℝ) ≤ M) (hp : 0 < potential g r S A) :
    ∃ x ∈ A, potential g r S (A.erase x) ≤ exp (-(r/2/M))*potential g r S A := by
  have hne : A.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he] at hp
    simp [potential,weight,hits,starts] at hp
  let V := potential g r S A
  have hv : r/2*V ≤ ∑ x ∈ A, (V-potential g r S (A.erase x)) := by
    unfold V potential
    rw [mul_sum]
    simp_rw [← sum_sub_distrib]
    rw [sum_comm (s:=A)]
    exact sum_le_sum fun d hd => column hr (hg d hd)
  have he : 1-r/2/M ≤ exp (-(r/2/M)) := by linarith [add_one_le_exp (-(r/2/M))]
  by_contra! hx
  have hl : ∑ x ∈ A, (V-potential g r S (A.erase x)) < ∑ _x ∈ A, (r/2/M*V) := by
    apply sum_lt_sum_of_nonempty hne
    intro x h
    have ht : exp (-(r/2/M))*V < potential g r S (A.erase x) := hx x h
    linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ V from hp.le)]
  rw [sum_const,nsmul_eq_mul] at hl
  have hb := mul_le_mul_of_nonneg_right ha
    (mul_nonneg (by positivity : 0 ≤ r/2/M) (show 0 ≤ V from hp.le))
  rw [← mul_assoc M,mul_div_cancel₀ _ hm.ne'] at hb
  exact (not_lt_of_ge (hb.trans hv)) hl

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.step
