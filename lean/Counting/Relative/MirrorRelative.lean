import Counting.Relative.MirrorDenom

noncomputable section
namespace RulerInterval.Relative
open Finset Real Greedy Filter Topology

def shortSym (h S : ℕ) := ∑ m ∈ range (S+1), (shortPal h m S).card

lemma sum_pal (S : ℕ) : symmetric S = ∑ m ∈ range (S+1), (pal m S).card := by
  simp [symmetric,pal,LMTransfer.fixed,sum_boole]

lemma symmetric_le (h S : ℕ) : symmetric S ≤ shortSym h S := by
  rw [sum_pal]
  exact sum_le_sum fun _ _ => card_le_card (included_pal _ _ _)

theorem mirror_surplus {K S : ℕ} (hk : 100000 ≤ K) (hl : 12000000 ≤ log K) (h : band K S) :
    (shortSym (8*horizon K) S:ℝ) - symmetric S ≤ exp (mainTerm (1/2) K - 296*loss K) := by
  rw [shortSym,sum_pal,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
  apply le_trans (b:=∑ _m ∈ range (S+1), exp (mainTerm (1/2) K-300*loss K))
  · apply sum_le_sum
    intro m hm
    have he := half_per_length hk hl h (Nat.le_of_lt_succ (mem_range.mp hm))
    rw [excess_card,Nat.cast_sub (card_le_card (included_pal _ _ _))] at he
    exact he
  rw [sum_const,card_range,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (poly_bound (by omega : 30 ≤ K) hl
    (wide_poly hk h)) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

theorem mirror_relative : ∀ᶠ S : ℕ in atTop, let K := spanIndex S;
    let ratio := (shortSym (8*horizon K) S:ℝ) / symmetric S
    1 ≤ ratio ∧ ratio ≤ 1 + exp (-(292*loss K)) := by
  filter_upwards [spanIndex_limit.eventually (eventually_ge_atTop 100000),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp spanIndex_limit)).eventually
      (eventually_ge_atTop 12000000),spanIndex_limit.eventually mirror_floor]
    with S hk hl hf
  intro K ratio
  have h := span_band (S:=S) (by omega)
  have hp := symmetric_pos (by omega : 30 ≤ K) h
  refine ⟨(one_le_div hp).mpr (Nat.cast_le.mpr (symmetric_le _ _)),(div_le_iff₀ hp).mpr ?_⟩
  rw [add_mul,one_mul,add_comm]
  apply sub_le_iff_le_add.mp
  apply (mirror_surplus hk hl h).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hf S h) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith

theorem mirror_limit :
    Tendsto (fun S => (shortSym (8*horizon (spanIndex S)) S:ℝ) / symmetric S) atTop (𝓝 1) := by
  have ht := (loss_limit.comp spanIndex_limit).const_mul_atTop (by norm_num : (0:ℝ)<292)
  have h := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_add 1
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (mirror_relative.mono fun _ he => he.1) (mirror_relative.mono fun _ he => he.2)

end RulerInterval.Relative
#print axioms RulerInterval.Relative.mirror_relative
#print axioms RulerInterval.Relative.mirror_limit
