import Counting.Complements.SteinGap
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace ComplementPairs.Stage.Threshold
open Polynomial Adjacency Finset Greedy Real RulerInterval.Pairs
noncomputable section


lemma log_fact (b : ℕ) (hb : 1 ≤ b) :
    log (b.factorial:ℝ) ≤ (b:ℝ)*log b-b+1+log b/2 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hp : 0 < (n:ℝ) := by positivity
    have h := le_log_one_add_of_nonneg (by positivity : (0:ℝ) ≤ 1/n)
    rw [show 1+1/(n:ℝ) = (n+1)/n by field_simp,log_div (by positivity) hp.ne'] at h
    have h1 : 1 ≤ ((n:ℝ)+1/2)*(log (n+1:ℝ)-log n) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)+1/2))
      apply le_of_eq
      field_simp
      ring
    rw [LMScale.fact_succ,Nat.cast_succ]
    linarith

lemma center_mass {m : ℝ} {b : ℕ} (hb : 1 ≤ b) (hm : 0 < m)
    (hc : (m-b)^2 ≤ m) :
    exp (-2) / √(b:ℝ) ≤ poisson m b := by
  have hp : (0:ℝ) < b := by positivity
  have h := log_le_sub_one_of_pos (show 0 < (b:ℝ)/m by positivity)
  rw [log_div hp.ne' hm.ne'] at h
  have h1 : (b:ℝ)*(log b-log m) ≤ (b:ℝ)-m+1 := by
    refine (mul_le_mul_of_nonneg_left h hp.le).trans ?_
    rw [mul_sub,mul_one,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hm]
    nlinarith
  unfold poisson
  rw [← log_le_log_iff (by positivity) (by positivity),log_div (by positivity) (by positivity),
    log_sqrt hp.le,log_exp,log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_pow]
  linarith [log_fact b hb]

lemma tail_lower {m z : ℝ} {b c : ℕ} (hbc : b ≤ c) (hu : b = c ∨ z = 1) (hb : 1 ≤ b) (hz : 0 < z) (hm : 0 < m)
    (hc : (m-b)^2 ≤ m) :
    exp (-2) / √(b:ℝ) ≤ tail m z c := by
  have he : angle z c b = 1 := by rcases hu with rfl|rfl <;> simp [angle,hbc]
  apply (center_mass hb hm hc).trans
  unfold tail
  simpa only [he,one_mul] using
    (single_le_sum (f:=fun k => angle z c k * poisson m k)
      (fun k _ => mul_nonneg (by unfold angle; split <;> positivity) (pois_pos hm k).le)
      (show b ∈ range (c+1) by simp; omega))

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.tail_lower
