import Counting.LowerBounds.DeletionPairs

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}
variable {r M δ : ℝ} {S : Finset ℕ}

def weight (g : ℕ → ℕ) (r : ℝ) (A : Finset ℕ) (d : ℕ) :=
  if g d < hits A d then exp (r/(g d:ℝ)*(hits A d-(g d:ℝ))) else 0

lemma nn (g : ℕ → ℕ) (r : ℝ) (A : Finset ℕ) (d : ℕ) : 0 ≤ weight g r A d := by
  unfold weight
  split <;> positivity

lemma mono (hr : 0 < r) (h : A ⊆ B) (g : ℕ → ℕ) (d : ℕ) :
    weight g r A d ≤ weight g r B d := by
  have hh : hits A d ≤ hits B d := card_le_card (starts_mono h d)
  by_cases hd : g d < hits A d
  · rw [weight,weight,if_pos hd,if_pos (lt_of_lt_of_le hd hh),exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (Nat.cast_le.mpr hh) le_rfl) (by positivity)
  · rw [weight,if_neg hd]
    exact nn _ _ _ _

lemma decay (hr : 0 < r) (hd : r ≤ g d) (hx : x ∈ starts A d) :
    r/(g d:ℝ)/2*weight g r A d ≤ weight g r A d-weight g r (A.erase x) d := by
  have hp := hr.trans_le hd
  let t := r/(g d:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := (div_le_one hp).mpr hd
  have he : exp (-t) ≤ 1-t/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have := mul_le_mul_of_nonneg_right (add_one_le_exp t) (by linarith : 0 ≤ 1-t/2)
    nlinarith
  have h : weight g r (A.erase x) d ≤ exp (-t)*weight g r A d := by
    by_cases hh : g d < hits (A.erase x) d
    · rw [weight,weight,if_pos hh,if_pos (hh.trans (erase_hit hx)),← exp_add,exp_le_exp]
      have hb : (hits (A.erase x) d:ℝ)+1 ≤ hits A d := by exact_mod_cast erase_hit hx
      unfold t
      linarith [mul_le_mul_of_nonneg_left hb ht.le]
    · rw [weight,if_neg hh]
      exact mul_nonneg (exp_pos _).le (nn _ _ _ _)
  change t/2*_ ≤ _
  linarith [mul_le_mul_of_nonneg_right he (nn g r A d)]

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.decay
