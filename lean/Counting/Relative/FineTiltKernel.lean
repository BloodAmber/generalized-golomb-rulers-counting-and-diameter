import Counting.Relative.FineTiltTargets

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S R : ℕ} {c : ℝ}

variable (h : TiltRange K R c)
include h

def heat (K : ℕ) (c : ℝ) := c*log K/K/4
def bias (K : ℕ) (c : ℝ) := (c-1)*log K
def height (K R : ℕ) (c : ℝ) := Soft.height (heat K c) (R*K)
def price (K R : ℕ) (c : ℝ) := MarkTilt.fee (heat K c) (bias K c) (R*K)
def weight (K R : ℕ) (c : ℝ) (y x : ℕ) :=
  height K R c x * exp (bias K c-(4*heat K c*x+price K R c x+price K R c (x+y)))

lemma heat_pos : 0 < heat K c := by
  have := h.pos
  have hl := h.hl
  have hk := h.hk
  have : 0 < log K := by linarith
  unfold heat
  positivity

lemma weight_small (y : ℕ) {x : ℕ} (hx : x ∈ Icc 1 (R*K)) :
    weight K R c y x ≤ 1 := by
  unfold weight price height
  rw [sub_add_eq_sub_sub,sub_eq_add_neg (bias K c-_),exp_add,← mul_assoc,
    MarkTilt.first (heat_pos h) (bias K c) hx]
  exact (mul_le_of_le_one_right (MarkTilt.bounds (heat_pos h) (bias K c) x).1
    (exp_le_one_iff.mpr (neg_nonpos.mpr (MarkTilt.nn (heat_pos h) (bias K c) _ _)))).trans
    (MarkTilt.bounds (heat_pos h) (bias K c) x).2

lemma weight_remote (hn : (n:ℝ) ≤ (K:ℝ)^4) (y : ℕ) :
    ∑ x ∈ Icc (R*K+1) n, weight K R c y x ≤ 1 := by
  have hk := h.hk
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have ha := heat_pos h
  have he : 4*heat K c*K = c*log K := by unfold heat; field_simp; ring
  have hR : (R:ℝ) ≤ K := h.upper.trans (by
    have hx : 1 ≤ base K := by nlinarith [base_large K h.hl,h.hl]
    simpa [base_pow K (by omega)] using pow_le_pow_right₀ hx (by decide : 1 ≤ 120))
  apply le_trans (b:=∑ _x ∈ Icc (R*K+1) n, ((K:ℝ)^2+1)*exp (-(7*log K)))
  · apply sum_le_sum
    intro x hx
    have hx' := (mem_Icc.mp hx).1
    rw [weight,height,Soft.height,if_neg (by simp only [mem_Icc]; omega)]
    apply mul_le_mul _ _ (exp_pos _).le (by positivity)
    · push_cast; nlinarith
    apply exp_le_exp.mpr
    unfold price
    rw [show bias K c = (c-1)*log K by rfl]
    have hl : 0 < log K := by linarith [h.hl]
    have eq : 4 * heat K c * K * R = c * log K * R := by rw [he]
    linarith [mul_le_mul_of_nonneg_left (show (R:ℝ)*K ≤ x by exact_mod_cast (show R*K ≤ x by omega))
      ha.le,MarkTilt.nn ha ((c-1)*log K) (R*K) x,MarkTilt.nn ha ((c-1)*log K) (R*K) (x+y),
      mul_le_mul_of_nonneg_right h.far hl.le,congrArg (fun z : ℝ => z*R) he]
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,exp_neg,show (7:ℝ) = ↑(7:ℕ) by norm_num,
    exp_nat_mul,exp_log hp,← mul_assoc,← div_eq_mul_inv,div_le_one (by positivity)]
  have hh : ((n+1-(R*K+1):ℕ):ℝ) ≤ (K:ℝ)^4 :=
    le_trans (Nat.cast_le.mpr (by omega : n+1-(R*K+1) ≤ n)) hn
  apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right hk' (pow_nonneg hp.le 6),pow_le_pow_right₀ (show (1:ℝ) ≤ K by linarith) (by decide : 4 ≤ 6)]

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.weight_remote
