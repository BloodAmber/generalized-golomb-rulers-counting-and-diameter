import Counting.Complements.MatchLaw

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open ComplementPairs.Stage.Threshold RulerInterval.Pairs

open Real

lemma sup_solution {m : ℝ} (hm : 1 ≤ m) {h : ℕ → ℝ}
    (hc : ∀ i, |h i| ≤ 1) (hs : HasSum (fun k => h k * poisson m k) 0) (n : ℕ) :
    |solution m h n| ≤ 7/√m := by
  have hp : 0 < m := by linarith
  have hr : 0 < √m := by positivity
  have hr1 : 1 ≤ √m := by simpa using sqrt_le_sqrt hm
  have aux (i : ℕ) (hd : √m ≤ |m-i|) : |solution m h i| ≤ 1/√m := by
    by_cases hi : i = 0
    · simp only [hi,solution,Nat.cast_zero,zero_mul,div_zero,abs_zero]; positivity
    have hh : |(m-i)*solution m h i| ≤ 1 := by
      have := pois_pos hp i
      rw [solution,← mul_div_assoc,abs_div,abs_of_pos (by positivity : 0 < (i:ℝ)*poisson m i),
        div_le_iff₀ (by positivity),one_mul]
      exact prefix_bound hp hc hs i
    rw [abs_mul] at hh
    rw [le_div_iff₀ hr,mul_comm]
    exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans hh
  by_cases hn : √m ≤ |m-n|
  · exact (aux n hn).trans (div_le_div_of_nonneg_right (by norm_num) hr.le)
  let k := ⌈2*√m⌉₊
  have hk : 2*√m ≤ k := Nat.le_ceil _
  have hu : (k:ℝ) ≤ 3*√m := by
    have hh : (k:ℝ) < 2*√m + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have ht : √m ≤ |m-(n+k:ℕ)| := by
    push_cast
    apply le_trans _ (neg_le_abs _)
    linarith [le_abs_self (m-n)]
  have hl := Board.path_bound (solution_diff hp hc hs) (n+k) n
  rw [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)] at hl
  have he : (k:ℝ)*(2/m) ≤ 6/√m := by
    rw [← mul_div_assoc,div_le_div_iff₀ hp hr]
    nlinarith [sq_sqrt hp.le,mul_le_mul_of_nonneg_right hu hr.le]
  have hh := (abs_sub_le_iff.mp (hl.trans he))
  have hh' := abs_le.mp (aux (n+k) ht)
  rw [show 7/√m = 6/√m+1/√m by ring]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end SlotMatch
#print axioms SlotMatch.sup_solution
