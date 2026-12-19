import Counting.Relative.TargetBound

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n : ℕ} {δ : ℝ}
local notation "β" => rate K δ

lemma reserve (h : Ready K δ) (n y : ℕ) :
    (∑ x ∈ Icc 1 n, term K δ y x) + 1/β ≤ height K δ y := by
  have nn (x : ℕ) : 0 ≤ term K δ y x :=
    mul_nonneg (lt_trans zero_lt_one (h.hp x)).le (exp_pos _).le
  have hb := h.bp
  apply le_trans (add_le_add (split_ranges _ nn n K) le_rfl)
  have ha := add_le_add ((sum_le_sum (fun x hx => h.near y hx)).trans
    (backward_series (half_pos h.bp) (by linarith [h.bs]) (K-y))) (h.center y)
  have hf : ∑ x ∈ Icc (K+1) n, term K δ y x ≤ (K:ℝ)*(exp (-(β*K))/β) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (forward_series h.bp K n) h.kpos.le)
    rw [mul_sum]
    exact sum_le_sum fun x hx => h.far (mem_Icc.mp hx).1 y
  have he : (K:ℝ)*(exp (-(β*K))/β) = 1/β := by
    rw [h.be,exp_neg,exp_log h.kpos]
    have := h.kpos
    field_simp
  linarith [(split_ranges _ nn K (K-y)).trans ha,h.absorb y,exp_pos (-δ),
    show 0 < 2/(β/2) by positivity]

lemma one_term (h : Ready K δ) (y : ℕ) {x : ℕ} (hx : 1 ≤ x) : term K δ y x ≤ 1 := by
  by_cases hh : x ≤ K
  · rw [h.inside (mem_Icc.mpr ⟨hx,hh⟩),← exp_add,exp_le_one_iff]
    linarith [h.nn (x+y),h.pos]
  apply (h.far (by omega : K < x) y).trans
  have ht := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hh) : (K:ℝ) ≤ x) h.bp.le
  apply le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ht)) h.kpos.le)
  rw [h.be,exp_neg,exp_log h.kpos,mul_inv_cancel₀ h.kpos.ne']

lemma remote (h : Ready K δ) (hn : (n:ℝ) ≤ (K:ℝ)^4) (y : ℕ) :
    ∑ x ∈ Icc (6*K+1) n, term K δ y x ≤ 1 := by
  have hp := h.kpos
  apply le_trans (b:=∑ _x ∈ Icc (6*K+1) n, (K:ℝ)*exp (-(6*log K)))
  · apply sum_le_sum
    intro x hx
    have hx' := (mem_Icc.mp hx).1
    apply (h.far (by omega : K < x) y).trans
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (show 6*(K:ℝ) ≤ x by exact_mod_cast (show 6*K ≤ x by omega))
      h.bp.le,h.be]
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,exp_neg,show (6:ℝ) = ↑(6:ℕ) by norm_num,
    exp_nat_mul,exp_log hp,← mul_assoc,← div_eq_mul_inv,div_le_one (by positivity)]
  have hh : ((n+1-(6*K+1):ℕ):ℝ) ≤ (K:ℝ)^4 :=
    le_trans (Nat.cast_le.mpr (by omega : n+1-(6*K+1) ≤ n)) hn
  exact le_trans (mul_le_mul_of_nonneg_right hh hp.le)
    (by rw [← pow_succ]; exact pow_le_pow_right₀ h.big.le (by decide))

end RulerInterval.Relative
#print axioms RulerInterval.Relative.reserve
