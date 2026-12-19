import IntervalUpper

namespace RulerInterval
open Finset Real
noncomputable section
variable {K : ℕ} {δ : ℝ}
local notation "H" => height K δ
local notation "W" => price K δ
local notation "β" => rate K δ

lemma Ready.logK (h : Ready K δ) : 0 ≤ log K := by
  exact log_nonneg ((h.hp K).le.trans (h.hcap K))

lemma Ready.beta_log (h : Ready K δ) : β*K ≤ log K := by
  rw [h.be]
  exact log_le_log (lt_trans zero_lt_one h.scale)
    (mul_le_of_le_one_left h.kpos.le h.small)

lemma Ready.price_le (h : Ready K δ) {i : ℕ} (hi : i ∈ Icc 1 K) :
    W i ≤ log K+1 := by
  rw [price,if_pos hi]
  have hh := log_le_log (lt_trans zero_lt_one (h.hp i)) (h.hcap i)
  linarith [h.small,mul_nonneg h.bp.le (Nat.cast_nonneg (α:=ℝ) i)]

lemma Ready.clipped (h : Ready K δ) {i : ℕ} (hi : i ∈ Icc 1 K) :
    (i:ℝ)*W i ≤ (i:ℝ)*log i + i*δ + δ*K - β*(i:ℝ)^2 := by
  obtain ⟨hi1,hik⟩ := mem_Icc.mp hi
  have hip : 0 < (i:ℝ) := by exact_mod_cast hi1
  have hh := lt_trans zero_lt_one (h.hp i)
  have ht := log_le_sub_one_of_pos (div_pos hh hip)
  rw [log_div hh.ne' hip.ne'] at ht
  have hm := mul_le_mul_of_nonneg_right ht hip.le
  rw [sub_mul (H i / i), div_mul_cancel₀ _ hip.ne'] at hm
  have hu : H i ≤ δ*K + i := by
    rw [height,min_eq_left hik]
    exact max_le (by simp) (le_add_of_nonneg_left (mul_nonneg h.pos.le h.kpos.le))
  rw [price,if_pos hi]
  linarith

lemma Ready.log_card (h : Ready K δ) (f : ℕ → ℕ) (n : ℕ)
    (hk : 3 ≤ (K:ℝ)) (hn : (n:ℝ) ≤ (K:ℝ)^4) :
    log (sets n f).card ≤ cost β W K n f + 10 * log K := by
  have hp : 0 ≤ cost β W K n f := add_nonneg (mul_nonneg h.bp.le (Nat.cast_nonneg _))
    (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (h.nn i))
  have hne : ∅ ∈ sets n f := by
    classical
    simp [sets,Marks.sorted,Marks.differences]
  have hc : 0 < ((sets n f).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hne⟩)
  have hK := h.kpos
  have hv : (1:ℝ) ≤ (K:ℝ)^4 := one_le_pow₀ (by linarith)
  have h9 : (1:ℝ) ≤ (K:ℝ)^9 := one_le_pow₀ (by linarith)
  have hx : (n:ℝ)*(n+1)*K ≤ 2*(K:ℝ)^9 := calc
    _ ≤ (K:ℝ)^4*(2*(K:ℝ)^4)*K := by
      gcongr
      linarith
    _ = _ := by ring
  have hem : 1 + (n:ℝ)*(n+1)*K ≤ (K:ℝ)^10 := by
    linarith [mul_le_mul_of_nonneg_right hk (pow_nonneg hK.le 9)]
  rw [log_le_iff_le_exp hc,exp_add,show exp (10*log K) = (K:ℝ)^10 by
    simpa [exp_log hK] using exp_nat_mul (log (K:ℝ)) 10]
  apply (upper h n f).trans
  linarith [mul_le_mul_of_nonneg_left hem (exp_pos (cost β W K n f)).le,one_le_exp hp]

end
end RulerInterval
#print axioms RulerInterval.Ready.clipped
#print axioms RulerInterval.Ready.log_card
