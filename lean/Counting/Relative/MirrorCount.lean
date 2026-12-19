import Counting.Relative.MirrorLower
import Counting.Interval.LinearCount

noncomputable section
namespace RulerInterval.Relative
open Greedy Real Filter Topology Finset

lemma half_envelopes : LinearLower halfCap (1/2) ∧ LinearUpper halfCap (1/2) := by
  constructor <;> refine ⟨1,1,by norm_num,by norm_num,Eventually.of_forall fun i => ?_⟩ <;>
    rw [sub_self,Real.rpow_zero]
  · have h : (i:ℝ) ≤ 2*(halfCap i:ℝ)+2 := by
      exact_mod_cast (show i ≤ 2*halfCap i+2 by unfold halfCap; omega)
    linarith
  · have h : 2*(halfCap i:ℝ) ≤ i := by
      exact_mod_cast (show 2*halfCap i ≤ i by unfold halfCap; omega)
    linarith

lemma half_shift {K : ℕ} (hk : 30 ≤ (K:ℝ)) :
    mainTerm (1/2) (K+3) ≤ mainTerm (1/2) K + 4*K*(log K+1) := by
  have hp : 0 < (K:ℝ) := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < ((K:ℝ)+3)/K by positivity)
  rw [log_div (by positivity) hp.ne'] at hl
  have ht : log ((K:ℝ)+3)-log K ≤ 3/K := by
    rw [add_div,div_self hp.ne'] at hl
    linarith
  have ha := mul_le_mul_of_nonneg_left ht (sq_nonneg ((K:ℝ)+3))
  have hb : ((K:ℝ)+3)^2*(3/K) ≤ 6*K := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    nlinarith
  have hc := log_nonneg (show 1 ≤ (K:ℝ) by linarith)
  unfold mainTerm
  push_cast
  nlinarith [ha.trans hb,mul_le_mul_of_nonneg_right hk hc]

lemma mirror_logs {K S : ℕ} (hk : 30 ≤ K) (h : band K S) :
    log (sets (innerSize K) halfCap).card ≤ 3*log K + log (symmetric S) ∧
    log (symmetric S) ≤ 3*log K + log (sets (S/2+1) halfCap).card := by
  have hr : 30 ≤ (K:ℝ) := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have hs : 2 ≤ (S:ℝ) := by nlinarith [h.1,show 0 ≤ (K:ℝ)^3 by positivity]
  have hm : 1 ≤ symmetric S := by
    rw [← pal_card]
    exact card_pos.mpr ⟨_,reflected (g:=[]) (by simp) (by simp [segSums])
      (by have : 2 ≤ S := by exact_mod_cast hs
          simpa)⟩
  have ham : 1 ≤ (symmetric S:ℝ) := by exact_mod_cast hm
  have hm' : 0 < (symmetric S:ℝ) := by linarith
  have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ (K:ℝ)+3)
    (show (K:ℝ)+3 ≤ 6/5*K by linarith) 3
  have hbig := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 30) hr 3
  have hi : (innerSize K:ℝ)+1 ≤ (K:ℝ)^3 := by
    nlinarith [(inner_bounds hk).2]
  have hj : (S:ℝ)+1 ≤ (K:ℝ)^3 := by linarith [h.2]
  have he (a b : ℕ) (ha : 0 < (a:ℝ)) (hab : (a:ℝ) ≤ (K:ℝ)^3*b) :
      log a ≤ 3*log K + log b := by
    have hb : (b:ℝ) ≠ 0 := by intro e; rw [e,mul_zero] at hab; linarith
    have hh := Real.log_le_log ha hab
    rw [log_mul (by positivity) hb,log_pow] at hh
    norm_num at hh
    exact hh
  constructor
  · refine he _ _ ?_ ?_
    · exact Nat.cast_pos.mpr (card_pos.mpr ⟨∅,by simp [sets,Marks.sorted,Marks.differences]⟩)
    have hl := Nat.cast_le (α:=ℝ) |>.mpr (mirror_lower hk h)
    push_cast at hl
    nlinarith [mul_le_mul_of_nonneg_right hi hm'.le]
  · apply he _ _ hm'
    have hu := Nat.cast_le (α:=ℝ) |>.mpr (mirror_upper S)
    push_cast at hu
    exact hu.trans (mul_le_mul_of_nonneg_right hj (by positivity))


theorem mirror_count {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ S : ℕ in atTop, let K := spanIndex S;
      |log (symmetric S) - mainTerm (1/2) K| ≤ ε*(K:ℝ)^2 := by
  have hc : (0:ℝ) < 1/2 := by norm_num
  have hd : 0 < ε/8 := by positivity
  have ht : Tendsto (fun S => spanIndex S + 3) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) spanIndex_limit
  filter_upwards [spanIndex_limit.eventually (eventually_ge_atTop 30),
    spanIndex_limit.eventually (interval_lower_K hc half_envelopes.1 hd),
    ht.eventually (interval_upper_K hc half_envelopes.2 hd),
    ((log_error (by norm_num : (0:ℝ)<1)).comp spanIndex_limit).eventually
      (gt_mem_nhds (show 0 < ε/16 by positivity))] with S hk hl hu he'
  intro K
  have hr : 30 ≤ (K:ℝ) := by exact_mod_cast hk
  have hp : 0 < (K:ℝ) := by linarith
  have h := span_band (S:=S) (by omega)
  obtain ⟨ha,hb⟩ := mirror_logs hk h
  obtain ⟨hi,hj⟩ := inner_bounds hk
  specialize hl _ hi hj
  have hn : ((S/2+1:ℕ):ℝ) ≤ 1/2*((↑(K+3:ℕ):ℝ)+1)^3/3 := by
    have hf : 2*((S/2:ℕ):ℝ) ≤ S := by exact_mod_cast (show 2*(S/2) ≤ S by omega)
    push_cast
    have hh : (S:ℝ) ≤ ((K:ℝ)+3)^3/3 := h.2
    nlinarith
  specialize hu _ hn
  change (log K + 1)/(K:ℝ)^(1:ℝ) < ε/16 at he'
  rw [Real.rpow_one,div_lt_iff₀ hp] at he'
  have ht' := mul_lt_mul_of_pos_right he' hp
  have hm := mul_le_mul_of_nonneg_left (show ((K:ℝ)+3)^2 ≤ 2*(K:ℝ)^2 by nlinarith) hd.le
  have hz := log_nonneg (show 1 ≤ (K:ℝ) by linarith)
  have hw := mul_le_mul_of_nonneg_right hr hz
  have hs := half_shift hr
  change log (sets (S/2+1) halfCap).card ≤ mainTerm (1/2) (K+3) + ε/8*(↑(K+3:ℕ):ℝ)^2 at hu
  push_cast at hu
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hl,hu,ht',hm,hz,hw,hs,hr,show 0 < ε*(K:ℝ)^2 by positivity]


theorem mirror_fraction {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ S : ℕ in atTop, let K := spanIndex S;
      (symmetric S:ℝ) ≤ directed S * exp (-mainTerm (1/2) K + ε*(K:ℝ)^2) := by
  filter_upwards [mirror_count (show 0 < ε/2 by positivity),
    spanIndex_limit.eventually (eventually_ge_atTop 100000),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp spanIndex_limit)).eventually
      (eventually_ge_atTop (max 12000000 (140/ε)))] with S hm hk hl
  intro K
  obtain ⟨hl1,hl2⟩ := max_le_iff.mp (show max 12000000 (140/ε) ≤ log K from hl)
  have hd := (band_lower hk hl1 (span_band (S:=S) (by omega))).1
  have hh : 70*loss K ≤ ε/2*(K:ℝ)^2 := by
    unfold loss
    rw [← mul_div_assoc,div_le_iff₀ (show 0 < log K by linarith)]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hl2) (sq_nonneg (K:ℝ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
  rw [← exp_add]
  rcases (Nat.cast_nonneg (α:=ℝ) (symmetric S)).eq_or_lt with h|h
  · rw [← h]; exact (exp_pos _).le
  rw [← log_le_iff_le_exp h]
  have hm' := (abs_le.mp hm).2
  have ht : mainTerm 1 K = 2*mainTerm (1/2) K := by unfold mainTerm; ring
  linarith

end RulerInterval.Relative
#print axioms RulerInterval.Relative.mirror_count
#print axioms RulerInterval.Relative.mirror_fraction
