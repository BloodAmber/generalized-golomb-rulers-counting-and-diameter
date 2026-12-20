import Counting.Relative.FineReserve

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real LMTransfer
open LMScale (base base_large base_pow)
variable {K n H m S : ℕ}

theorem interval_row (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hn : (n:ℝ) ≤ (K:ℝ)^4) {g : List ℕ} (hp : ∀ x ∈ g, 0 < x)
    (hv : legalTo K g) (y d : ℕ) :
    ∑ x ∈ Icc 1 n, entry K y x * exp (((prefixSums (x::g)).count d:ℝ)*(log K/6))
      ≤ Y K y * exp (toll K) := by
  let F (x : ℕ) := if d ∈ prefixSums (x::g) then entry K y x else 0
  have ht (x) : 0 ≤ entry K y x := mul_nonneg (zero_lt_one.trans_le (MarkTilt.height_one (positive hk) (6*K) x)).le (exp_pos _).le
  have hF (x) : 0 ≤ F x := by unfold F; split <;> simp [ht]
  have hb : ∑ x ∈ Icc 1 n, F x ≤ 16*base K^80+1 := by
    apply (split_ranges F hF n (6*K)).trans
    apply add_le_add
    · unfold F
      rw [← sum_filter]
      apply le_trans _ (target_bound hk hl hp hv d)
      simpa [targets] using sum_le_sum (s:=targets (6*K) d g)
        (fun x hx => small hk y (mem_filter.mp hx).1)
    · apply le_trans _ (remote hk hn y)
      exact sum_le_sum fun x _ => by unfold F; split <;> simp [ht]
  apply le_trans (b:=∑ x ∈ Icc 1 n, (entry K y x + F x * exp (log K/6)))
  · apply sum_le_sum
    intro x hx
    rw [single (List.forall_mem_cons.mpr ⟨(mem_Icc.mp hx).1,hp⟩)]
    unfold F
    split <;> simp [ht]
  rw [sum_add_distrib,← sum_mul]
  apply le_trans _ (reserve hk hl y)
  apply add_le_add _ (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
  exact (split_ranges _ ht n (6*K)).trans
    (add_le_add (MarkTilt.row (positive hk) 0 (6*K) y) (remote hk hn y))

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.interval_row
