import Counting.LowerBounds.LayerMidpoint

noncomputable section
namespace RulerInterval.Layers
open Finset Shannon
variable {T R N L : ℕ} {q : ℕ → ℝ}

open Real

lemma tilt_bound (x p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    binary p - x*p ≤ log (1+exp (-x)) := by
  have h₁ := Shannon.point (N:=1+exp x) hp (by linarith [exp_pos x])
  have h₂ := Shannon.point (N:=1+exp (-x)) (sub_nonneg.mpr hu) (by linarith [exp_pos (-x)])
  have hl : log (1+exp x) = x + log (1+exp (-x)) := by
    have e : 1+exp x = exp x * (1+exp (-x)) := by
      rw [exp_neg,mul_add,mul_inv_cancel₀ (exp_pos x).ne',mul_one,add_comm]
    rw [e,log_mul (exp_pos x).ne' (by positivity),log_exp]
  have hv : 1/(1+exp x)+1/(1+exp (-x)) = 1 := by
    rw [exp_neg]
    field_simp
    ring
  rw [hl] at h₁
  unfold binary
  linarith

theorem Tail.optimal (h : Tail N q) {a : ℝ} (ha : 0 ≤ a) :
    score N a q ≤ score N a (gridTail N a) := by
  rw [grid_score,score,spread,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hu : q i ≤ 1 := by
    clear hi
    induction i with
    | zero => linarith [h.half]
    | succ i ih => exact (h.mono i (by omega)).trans (ih (by omega))
  have he := mul_le_mul_of_nonneg_left (tilt_bound (midpoint a i) (q i)
    (h.pos i hi').le hu) (by positivity : 0 ≤ 2*a)
  unfold midpoint at *
  linarith

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Tail.optimal
