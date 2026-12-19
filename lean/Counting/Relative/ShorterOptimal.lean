import Counting.Relative.TiltScale
import Counting.Relative.TiltTail

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset Real LMTransfer RulerEntropy Filter Topology
open LMScale (base entropy_gap classes free_count)

theorem shorter_optimal {K t : ℕ} (hk : 30 ≤ K) (hl : 12000000 ≤ log K) (ht : t ≤ K) :
    let m := K*(K+1)/2+t
    let S := greedySum lmCap (K+1) t
    let ratio := (short (depth K) m S:ℝ)/(2*(Marks.rulers m).ncard)
    1 ≤ ratio ∧ ratio ≤ 1 + exp (-(10*base K^222)) := by
  intro m S ratio
  have hm : m ≤ K^2 := by
    unfold m
    have : K*(K+1)+2*t ≤ 2*K^2 := by nlinarith
    omega
  let u := log (K:ℝ)/2
  have hu : 0 ≤ u := by unfold u; linarith
  obtain ⟨hh,hd,_,_⟩ := depth_bounds hk hl
  obtain ⟨hc,hgap⟩ := entropy_gap ht hk hl
  have he : N m S = 2*(classes K t).card := by
    unfold m S
    rw [size,greedy_layer,List.toFinset_card_of_nodup (ExactRuler.no_duplicates _ _ _),
      free_count (by omega)]
  have hcn : (classes K t).card ≤ N m S := by omega
  have hp : 0 < N m S := lt_of_lt_of_le (Nat.cast_pos.mp hc) hcn
  have ho : N m S = 2*(Marks.rulers m).ncard := greedy_count (K:=K) (t:=t) (by omega) hp
  have ha : 0 < (N m S:ℝ) := Nat.cast_pos.mpr hp
  have htilt := tilt_tail u hu hh (show m = _ from rfl) (show S = _ from rfl)
  have hprice := price_bound u ht
  have hx := overhead hk hl hm
  have hle := log_le_log hc (Nat.cast_le.mpr hcn)
  have hbound : (m+1:ℝ)*(price u (K+2)*product u (greedyList lmCap (K+1) t)) /
      exp (depth K*u) ≤ (N m S:ℝ)*exp (-(10*base K^222)) := by
    have hp' := mul_pos (price_pos u (K+2)) (product_pos u (greedyList lmCap (K+1) t))
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_div (by positivity) (exp_pos _).ne',log_mul (by positivity) hp'.ne',
      log_mul ha.ne' (exp_pos _).ne',log_exp,log_exp]
    unfold u at *
    linarith [hgap.2]
  have hr : ratio = (short (depth K) m S:ℝ)/(N m S:ℝ) := by
    unfold ratio
    rw [ho,Nat.cast_mul,Nat.cast_ofNat]
  rw [hr]
  constructor
  · apply (one_le_div ha).mpr
    rw [size,partial_eq]
    exact Nat.cast_le.mpr (card_le_card (full_subset _ _ _))
  · rw [div_le_iff₀ ha]
    linarith [htilt.trans hbound]

lemma base_limit : Tendsto base atTop atTop :=
  tendsto_exp_atTop.comp ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_div_const (by norm_num : (0:ℝ)<120))

theorem subexponential {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ t ≤ K,
      (budget (depth K):ℝ) ≤ exp (ε*((K*(K+1)/2+t : ℕ):ℝ)) := by
  filter_upwards [eventually_ge_atTop 30,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12000000),
    ((tendsto_pow_atTop (by decide : (18:ℕ) ≠ 0)).comp base_limit).eventually
      (eventually_ge_atTop (732/ε))] with K hk hl hb
  intro t ht
  apply (depth_budget hk hl).trans
  apply exp_le_exp.mpr
  have hm := (inventory_size (by omega : 3 ≤ K) ht rfl).2.1
  have h : 732 ≤ base K^18*ε := (div_le_iff₀ hε).mp hb
  have he : base K^18*base K^222 = (K:ℝ)^2 := by
    rw [← pow_add,show 18+222 = 120*2 by decide,pow_mul,LMScale.base_pow K (by omega)]
  have hp : 0 < base K := exp_pos _
  linarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ base K^222),
    mul_le_mul_of_nonneg_left hm hε.le,congrArg (fun x => ε*x) he]

theorem shorter_limit (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K : ℕ => (short (depth K) (K*(K+1)/2+t K)
      (greedySum lmCap (K+1) (t K)):ℝ) /
      (2*(Marks.rulers (K*(K+1)/2+t K)).ncard)) atTop (𝓝 1) := by
  have he := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (((tendsto_pow_atTop (by decide : (222:ℕ) ≠ 0)).comp base_limit).const_mul_atTop
      (by norm_num : (0:ℝ)<10)))).const_add 1
  rw [add_zero] at he
  have h := (eventually_ge_atTop (30:ℕ)).and (((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 12000000)).and ht)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (h.mono fun _ h => (shorter_optimal h.1 h.2.1 h.2.2).1)
    (h.mono fun _ h => (shorter_optimal h.1 h.2.1 h.2.2).2)

end RulerInterval.Relative
#print axioms RulerInterval.Relative.shorter_optimal
#print axioms RulerInterval.Relative.subexponential
#print axioms RulerInterval.Relative.shorter_limit
