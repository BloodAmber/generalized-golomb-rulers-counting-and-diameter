import RowComparison
namespace RulerInterval
open Real Finset RulerMixing
noncomputable section

lemma log_bet {u : ℝ} (hu : -(1/2) ≤ u) :
    exp (u-2*u^2) ≤ 1+u := by
  have hp : 0 < 1+u := by linarith
  rw [← le_log_iff_exp_le hp]
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at ht
  have hh := mul_le_mul_of_nonneg_right ht hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne'] at hh
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]

variable {K : ℕ} {δ : ℝ}
local notation "H" => height K δ

def forecastRow (K y : ℕ) (F : ℕ → ℝ) :=
  ∑ z : Fin (K+1), refTrans K (clip K y) z * F (z.val+1)

lemma forecast_bound (K y : ℕ) {F : ℕ → ℝ} (hf : ∀ x, |F x| ≤ 1) :
    |forecastRow K y F| ≤ 1 := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans _ (isProb_refTrans K (clip K y)).sum_eq_one.le
  apply sum_le_sum
  intro z _
  have hn := (isProb_refTrans K (clip K y)).nonneg z
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (hf _)

theorem row_bet (h : Ready K δ) (hs : 3 ≤ δ^2*K) (n y : ℕ)
    {F : ℕ → ℝ} (hf : ∀ x, |F x| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    (∑ x ∈ Icc 1 n, term K δ y x * exp (t*(F x-forecastRow K y F))) ≤
      H y * exp (8*t^2+2*δ) := by
  let u := fun x => t*(F x-forecastRow K y F)
  let G := fun x => 1+u x
  have hu (x) : |u x| ≤ 2*t := by
    unfold u
    rw [abs_mul,abs_of_nonneg ht,mul_comm]
    exact mul_le_mul_of_nonneg_right (by
      linarith [abs_sub (F x) (forecastRow K y F),hf x,forecast_bound K y hf]) ht
  have h1 (x) : 0 ≤ G x := by unfold G; linarith [(abs_le.mp (hu x)).1]
  have h2 (x) : G x ≤ 2 := by unfold G; linarith [(abs_le.mp (hu x)).2]
  have h3 : forecastRow K y G = 1 := by
    let p := refTrans K (clip K y)
    have hr (z : Fin (K+1)) : p z * G (z.val+1) =
        p z + t*(p z * F (z.val+1) - p z * forecastRow K y F) := by
      unfold G u
      ring
    change (∑ z, p z * G (z.val+1)) = 1
    simp only [hr,sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_mul]
    rw [show ∑ z, p z = 1 from (isProb_refTrans K _).sum_eq_one]
    change 1 + t*(forecastRow K y F - 1*forecastRow K y F) = 1
    ring
  have hh := transfer_row h hs n y G h1 h2
  change _ ≤ H y * (forecastRow K y G+δ*2) at hh
  rw [h3] at hh
  calc
    _ ≤ (∑ x ∈ Icc 1 n, term K δ y x * G x) * exp (8*t^2) := by
      rw [sum_mul]
      apply sum_le_sum
      intro x _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (zero_le_one.trans (h.hp x).le) (exp_pos _).le)
      have hh' := log_bet (show -(1/2) ≤ u x by linarith [(abs_le.mp (hu x)).1])
      apply le_trans _ (mul_le_mul_of_nonneg_right hh' (exp_pos (8*t^2)).le)
      rw [← exp_add,exp_le_exp]
      change u x ≤ _
      nlinarith [sq_le_sq.mpr ((hu x).trans (le_abs_self _))]
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
      rw [exp_add,mul_assoc,mul_comm (exp _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp (2*δ)]) (exp_pos _).le) (zero_le_one.trans (h.hp y).le)

end
end RulerInterval
#print axioms RulerInterval.row_bet
