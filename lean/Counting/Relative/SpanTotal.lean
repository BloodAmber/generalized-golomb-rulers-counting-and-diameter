import Counting.Relative.SpanLower
import Counting.Relative.IntervalTotal

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset Real LMTransfer Filter Topology

theorem bounded_span {K m S : ℕ} (hk : 100000 ≤ K) (hl : 12000000 ≤ log K)
    (hw : (S:ℝ) ≤ width K) (hcap : (m:ℝ)+1 ≤ (K:ℝ)^2/2+4*K)
    (hlow : exp (mainTerm 1 K-70*loss K) ≤ 2*(allSizes m S:ℝ)) :
    |(sumShort (horizon K) m S:ℝ)/(2*allSizes m S)-1| ≤ exp (-loss K) := by
  have hk' : (100000:ℝ) ≤ K := by exact_mod_cast hk
  have h30 : 30 ≤ K := by omega
  have hs : ((S+1:ℕ):ℝ) ≤ (K:ℝ)^3/2 := by
    unfold width at hw
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg (K:ℝ))]
  obtain ⟨hf,he⟩ := absorb hk' (by linarith) hcap hs
  obtain ⟨_,_,h2⟩ := sandwich_all (H:=horizon K) (S:=S) (by linarith : (1:ℝ) ≤ K) hcap
  have hpos := lt_of_lt_of_le (exp_pos _) hlow
  have hb : (m:ℝ)+1 ≤ (K:ℝ)^4 := by
    have h3 := pow_le_pow_right₀ (show 1 ≤ (K:ℝ) by linarith) (by decide : 2 ≤ 4)
    nlinarith
  have hm' : (m:ℝ)+1 ≤ exp (4*loss K) := by
    simpa using poly_bound h30 hl (n:=m+1) (by simpa using hb)
  have h1 : (sumShort (horizon K) m S:ℝ)-2*allSizes m S ≤
      (m+1:ℝ)*exp (mainTerm 1 K-270*loss K) := by
    have ha : (2:ℝ)*allSizes m S = ∑ r ∈ range (m+1), ((N r S:ℝ) + fixed r S) := by
      exact_mod_cast exact_all m S
    rw [ha,sumShort,Nat.cast_sum,← sum_sub_distrib,
      show (m+1:ℝ)*exp (mainTerm 1 K-270*loss K) =
        ∑ _r ∈ range (m+1), exp (mainTerm 1 K-270*loss K) by simp]
    apply sum_le_sum
    intro r hr
    have hr' : (r:ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))
    apply le_trans _ (per_span (m:=r) h30 hl hw (le_refl S) (by linarith))
    linarith [Nat.cast_nonneg (α:=ℝ) (fixed r S)]
  have hu : (sumShort (horizon K) m S:ℝ)-2*allSizes m S ≤
      2*allSizes m S*exp (-loss K) := by
    apply (h1.trans (mul_le_mul_of_nonneg_right hm' (exp_pos _).le)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hlow (exp_pos _).le)
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith [(loss_bounds h30 hl).2.1]
  have he' := (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (m+1:ℝ))).trans he
  have hw : exp ((K:ℝ)^2/2*(log K-1))*exp (-((K:ℝ)^2/8)) ≤
      2*allSizes m S*exp (-loss K) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hlow (exp_pos _).le)
    rw [← exp_add,← exp_add,exp_le_exp]
    unfold mainTerm loss
    have hv : (K:ℝ)^2/log K ≤ (K:ℝ)^2/1000 := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
    linarith [sq_nonneg (K:ℝ)]
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hpos]
    linarith [he'.trans hw]
  · rw [sub_le_iff_le_add,div_le_iff₀ hpos]
    linarith

theorem shorter_span {K t : ℕ} (hk : 100000 ≤ K) (hl : 12000000 ≤ log K) (ht : t ≤ K) :
    let m := K*(K+1)/2+t
    let S := greedySum lmCap (K+1) t
    |(sumShort (horizon K) m S:ℝ)/(2*(atSpan S).ncard)-1| ≤ exp (-loss K) := by
  intro m S
  rw [(all_sizes_eq K t).2]
  have hm : m = K*(K+1)/2+t := rfl
  have hcap := (inventory_size (by omega) ht hm).2.2
  have hn := (sandwich_all (H:=horizon K) (S:=S)
    (by exact_mod_cast (show 1 ≤ K by omega) : (1:ℝ) ≤ K) hcap).1
  exact bounded_span hk hl (span_width (by omega) ht) hcap
    ((span_lower (by omega) hl ht hm).trans hn)

theorem span_limit (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K : ℕ =>
      let S := greedySum lmCap (K+1) (t K)
      (sumShort (horizon K) (K*(K+1)/2+t K) S:ℝ)/(2*(atSpan S).ncard))
      atTop (𝓝 1) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    _ (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp loss_limit))
  filter_upwards [eventually_ge_atTop 100000,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12000000),ht] with K hk hl hh
  rw [Real.dist_eq]
  exact shorter_span hk hl hh

end RulerInterval.Relative
#print axioms RulerInterval.Relative.shorter_span
#print axioms RulerInterval.Relative.span_limit
