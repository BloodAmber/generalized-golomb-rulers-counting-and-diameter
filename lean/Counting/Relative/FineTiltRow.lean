import Counting.Relative.FineTiltReserve

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S R : ℕ} {c : ℝ}

variable (h : TiltRange K R c)
include h

theorem tilt_row
    (hn : (n:ℝ) ≤ (K:ℝ)^4) {g : List ℕ} (hp : ∀ x ∈ g, 0 < x)
    (hv : legalTo K g) (y d : ℕ) :
    ∑ x ∈ Icc 1 n, weight K R c y x * exp (((prefixSums (x::g)).count d:ℝ)*(log K/6))
      ≤ height K R c y * exp (toll K) := by
  let F (x : ℕ) := if d ∈ prefixSums (x::g) then weight K R c y x else 0
  have ht (x) : 0 ≤ weight K R c y x := mul_nonneg (zero_lt_one.trans_le (MarkTilt.height_one (heat_pos h) (R*K) x)).le (exp_pos _).le
  have hF (x) : 0 ≤ F x := by unfold F; split <;> simp [ht]
  have hb : ∑ x ∈ Icc 1 n, F x ≤ 11*base K^81+1 := by
    apply (split_ranges F hF n (R*K)).trans
    apply add_le_add
    · unfold F
      rw [← sum_filter]
      apply le_trans _ (wide_targets h.hk h.hl h.upper hp hv d)
      simpa [targets] using sum_le_sum (s:=targets (R*K) d g)
        (fun x hx => weight_small h y (mem_filter.mp hx).1)
    · apply le_trans _ (weight_remote h hn y)
      exact sum_le_sum fun x _ => by unfold F; split <;> simp [ht]
  apply le_trans (b:=∑ x ∈ Icc 1 n, (weight K R c y x + F x * exp (log K/6)))
  · apply sum_le_sum
    intro x hx
    rw [single (List.forall_mem_cons.mpr ⟨(mem_Icc.mp hx).1,hp⟩)]
    unfold F
    split <;> simp [ht]
  rw [sum_add_distrib,← sum_mul]
  apply le_trans _ (tilt_reserve h y)
  apply add_le_add _ (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
  exact (split_ranges _ ht n (R*K)).trans
    (add_le_add (MarkTilt.row (heat_pos h) (bias K c) (R*K) y) (weight_remote h hn y))

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.tilt_row
