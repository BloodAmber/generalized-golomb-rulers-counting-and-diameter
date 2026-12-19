import Counting.Relative.RowReserve

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n : ℕ} {δ : ℝ}
local notation "β" => rate K δ

lemma tilt_allowance (h : Ready K δ) (hk : 30 ≤ K) (hl : 12000000 ≤ log K) :
    (16*base K^80+1)*exp (log K/6) ≤ 1/β := by
  have hx : 17 ≤ base K := by nlinarith [base_large K hl]
  have h1 : 1 ≤ base K := by linarith
  have h2 : log K ≤ base K := by nlinarith [base_large K hl]
  have he : exp (log K/6) = base K^20 := by
    unfold base
    rw [← exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [he,le_div_iff₀ h.bp]
  apply le_of_mul_le_mul_right _ h.kpos
  rw [mul_assoc _ β,h.be,one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hm := mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ base K^101)
  linarith [pow_le_pow_right₀ h1 (by decide : 21 ≤ 101),
    pow_le_pow_right₀ h1 (by decide : 102 ≤ 120),base_pow K (by omega)]

theorem interval_row (h : Ready K δ) (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hn : (n:ℝ) ≤ (K:ℝ)^4) {g : List ℕ} (hp : ∀ x ∈ g, 0 < x)
    (hv : legalTo K g) (y d : ℕ) :
    ∑ x ∈ Icc 1 n, term K δ y x * exp (((prefixSums (x::g)).count d:ℝ)*(log K/6))
      ≤ height K δ y := by
  let F (x : ℕ) := if d ∈ prefixSums (x::g) then term K δ y x else 0
  have ht (x) : 0 ≤ term K δ y x := mul_nonneg (zero_lt_one.trans (h.hp x)).le (exp_pos _).le
  have hF (x) : 0 ≤ F x := by unfold F; split <;> simp [ht]
  have hb : ∑ x ∈ Icc 1 n, F x ≤ 16*base K^80+1 := by
    apply (split_ranges F hF n (6*K)).trans
    apply add_le_add
    · unfold F
      rw [← sum_filter]
      apply le_trans _ (target_bound hk hl hp hv d)
      simpa [targets] using sum_le_sum (s:=targets (6*K) d g)
        (fun x hx => one_term h y (mem_Icc.mp (mem_filter.mp hx).1).1)
    · apply le_trans _ (remote h hn y)
      exact sum_le_sum fun x _ => by unfold F; split <;> simp [ht]
  apply le_trans (b:=∑ x ∈ Icc 1 n, (term K δ y x + F x * exp (log K/6)))
  · apply sum_le_sum
    intro x hx
    rw [single (List.forall_mem_cons.mpr ⟨(mem_Icc.mp hx).1,hp⟩)]
    unfold F
    split <;> simp [ht]
  rw [sum_add_distrib,← sum_mul]
  exact le_trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
    (tilt_allowance h hk hl))) (reserve h n y)

end RulerInterval.Relative
#print axioms RulerInterval.Relative.interval_row
