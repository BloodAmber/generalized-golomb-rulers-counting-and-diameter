import Probability.Pairs.PairOutside

noncomputable section
namespace RulerInterval.Pairs
open Finset Real Filter
variable {f : ℕ → ℕ} {c ε : ℝ}

lemma row_budget (hc : 0 < c) (hu : LinearUpper f c) (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, (∑ y : Fin (K+1), (f (y.val+1):ℝ)) + 1 ≤
      (c/2+ε)*(K:ℝ)^2 := by
  obtain ⟨B,α,hb,hα,_,hf⟩ := envelope hc hu
  have h := error_small (c:=c) (A:=B) hα (show 0 < ε/8 by positivity)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h,
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max 1 ((6*c+4)/ε)))] with K herr hk
  obtain ⟨hk1,hk2⟩ := max_le_iff.mp (show max 1 ((6*c+4)/ε) ≤ (K:ℝ) from hk)
  have hsum : (∑ y : Fin (K+1), (f (y.val+1):ℝ)) =
      ∑ i ∈ Icc 1 (K+1), (f i:ℝ) := by
    refine sum_bij' (fun y _ => y.val+1)
      (fun i hi => ⟨i-1,by have := mem_Icc.mp hi; omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro y _
      simp only [mem_Icc]; omega
    · exact fun _ _ => mem_univ _
    · intro y _; ext; simp
    · intro i hi; have := mem_Icc.mp hi; simp; omega
    · intros; rfl
  rw [hsum]
  have hh := sum_le_sum (hf (K+1))
  rw [sum_add_distrib,← mul_sum,linear_sum,sum_const,nsmul_eq_mul,
    Nat.card_Icc,Nat.add_sub_cancel] at hh
  push_cast at hh herr
  have ht := le_mul_of_one_le_right
    (show 0 ≤ (4*c+10+B*((K:ℝ)+1)^(1-α))*((K:ℝ)+1) by positivity)
    (show 1 ≤ log ((K:ℝ)+1)+1 by linarith [log_nonneg (show 1 ≤ (K:ℝ)+1 by linarith)])
  have hs := mul_le_mul_of_nonneg_left (show ((K:ℝ)+1)^2 ≤ 4*(K:ℝ)^2 by nlinarith)
    (show 0 ≤ ε/8 by positivity)
  have hk3 := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hk2)
    (Nat.cast_nonneg (α:=ℝ) K)
  linarith [mul_le_mul_of_nonneg_left hk1 hc.le]

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.row_budget
