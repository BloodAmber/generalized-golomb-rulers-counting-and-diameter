import Counting.Relative.ScaleTail

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset Real LMTransfer Filter Topology
variable {K n : ℕ}

theorem total_tail (hk : 30 ≤ K) (hl : 12000000 ≤ log K) (hn : (n:ℝ) ≤ width K) :
    (total (horizon K) n:ℝ) - (sets n lmCap).card ≤ exp (mainTerm 1 K-250*loss K) := by
  have ht := hn.trans (width_le hk)
  have hb := poly_bound hk hl ht
  rw [LMTransfer.interval_count,total]
  push_cast
  rw [add_sub_add_left_eq_sub]
  let E := exp (mainTerm 1 K-270*loss K)
  apply le_trans (b:=∑ _a ∈ range n, ∑ _m ∈ range n, ∑ _S ∈ range n, E)
  · rw [← sum_sub_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun m hm => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun S hs => ?_
    split
    · exact per_span hk hl hn (mem_range.mp hs).le
        (le_trans (by exact_mod_cast (mem_range.mp hm : m+1 ≤ n)) ht)
    · simpa using (exp_pos (mainTerm 1 K-270*loss K)).le
  simp only [sum_const,card_range,nsmul_eq_mul]
  have hh : (n:ℝ)^3 ≤ exp (4*loss K)^3 := pow_le_pow_left₀ (by positivity) hb 3
  rw [← mul_assoc,← mul_assoc,← pow_two,← pow_succ]
  apply (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  norm_num
  linarith [(loss_bounds hk hl).2.1]

lemma lower_linear : LinearLower lmCap 1 := by
  refine ⟨1,1,by norm_num,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1] with i hi
  simp [lmCap,Nat.cast_sub hi]

theorem shorter_interval : ∀ᶠ n : ℕ in atTop,
    let K := RulerInterval.layer 1 n
    let ratio := (total (horizon K) n:ℝ)/(sets n lmCap).card
    1 ≤ ratio ∧ ratio ≤ 1+exp (-(loss K)) := by
  filter_upwards [lower_precision one_pos lower_linear,
    (layer_limit one_pos).eventually (eventually_ge_atTop 30),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (layer_limit one_pos))).eventually (eventually_ge_atTop 12000000)] with n h hk hl
  intro K ratio
  change 30 ≤ K at hk
  change 12000000 ≤ log K at hl
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < log K := by linarith
  have hsize : (n:ℝ) ≤ width K := by
    have he : (n:ℝ) ≤ 1*((K:ℝ)+1)^3/3 := (layer_bracket one_pos n).2
    unfold width
    nlinarith
  have hlow : mainTerm 1 K ≤ log (sets n lmCap).card + loss K := by
    have hh := h (1/log K) (by change 1 ≤ 1/log K*(log K+1)
                               rw [div_mul_eq_mul_div,one_mul,one_le_div hp]; linarith)
    change mainTerm 1 K ≤ log (sets n lmCap).card + 1*(1/log K)*(K:ℝ)^2 at hh
    rw [show 1*(1/log K)*(K:ℝ)^2 = loss K by unfold loss; ring] at hh
    exact hh
  have ha : 0 < ((sets n lmCap).card:ℝ) := by
    classical
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨∅,by simp [sets,Marks.sorted,Marks.differences]⟩)
  unfold ratio
  constructor
  · rw [one_le_div ha,← interval_transfer]
    exact Nat.cast_le.mpr (card_le_card (cut_sandwich (by omega) (horizon_bounds hk hl).1).1)
  rw [div_le_iff₀ ha,add_mul,one_mul,mul_comm (exp _),← sub_le_iff_le_add']
  apply (total_tail hk hl hsize).trans
  rw [← exp_log ha,← exp_add,exp_le_exp]
  linarith [(loss_bounds hk hl).2.1]

theorem horizon_subexponential {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, (budget (horizon K):ℝ) ≤ exp (ε*(K:ℝ)^2) := by
  filter_upwards [eventually_ge_atTop 30,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (max 12000000 (7206/ε)))] with K hk hl
  obtain ⟨h1,h2⟩ := max_le_iff.mp (show max 12000000 (7206/ε) ≤ log K from hl)
  apply (horizon_budget hk h1).trans
  rw [exp_le_exp,loss,← mul_div_assoc,div_le_iff₀ (by linarith : 0 < log K)]
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp h2) (sq_nonneg (K:ℝ))]

lemma loss_limit : Tendsto loss atTop atTop := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_atTop_mono' _ _ h
  filter_upwards [eventually_ge_atTop 30,h.eventually (eventually_ge_atTop 12000000)]
    with K hk hl
  exact (loss_bounds hk hl).2.1

theorem interval_limit :
    Tendsto (fun n => (total (horizon (RulerInterval.layer 1 n)) n:ℝ)/(sets n lmCap).card)
      atTop (𝓝 1) := by
  have h := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (loss_limit.comp (layer_limit one_pos)))).const_add 1
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (shorter_interval.mono fun _ he => he.1) (shorter_interval.mono fun _ he => he.2)

end RulerInterval.Relative
#print axioms RulerInterval.Relative.shorter_interval
#print axioms RulerInterval.Relative.interval_limit
#print axioms RulerInterval.Relative.horizon_subexponential
