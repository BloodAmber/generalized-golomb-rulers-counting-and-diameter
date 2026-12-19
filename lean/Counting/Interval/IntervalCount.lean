import Counting.Interval.IntervalLM
import Counting.Interval.IntervalEmbed

namespace RulerInterval
open Filter Real Greedy LMScale

theorem full_lower {K n : ℕ} (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hs : ((K:ℝ)+1)^3/3 ≤ n) :
    let m := cap lmCap (K+1)
    mainTerm 1 (K+1) ≤ log (sets n lmCap).card +
      (120*(m:ℝ)^((37:ℝ)/40) + ((K:ℝ)+1)/2*log ((K:ℝ)+1)) := by
  intro m
  have hm : m = K*(K+1)/2+0 := by simp [m,cap_lmCap_eq]
  obtain ⟨_,hpos,hest⟩ := count_layer (Nat.zero_le K) hk hl hm
  rw [identify (Nat.zero_le K) hk hl hm,Set.ncard_coe_Finset] at hpos hest
  have hh := log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr (embed_classes (fits hs)))
  have h2 : 2*(m:ℝ) = (K:ℝ)*(K+1) := by exact_mod_cast two_mul_cap_lmCap K
  have hK : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hb := lm_comparison (k:=(K:ℝ)+1) (m:=m) (by linarith) (by linarith)
  unfold mainTerm
  rw [Nat.cast_add,Nat.cast_one,one_mul]
  unfold leading at hest
  linarith [abs_le.mp hest |>.1]

theorem lm_lower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, mainTerm 1 (layer 1 n) ≤
      log (sets n lmCap).card + ε*(layer 1 n:ℝ)^2 := by
  have ht := layer_limit (by norm_num : (0:ℝ)<1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (12000000:ℝ)))
  filter_upwards [ht.eventually (lm_error he),ht.eventually (eventually_ge_atTop (N+31))]
    with n herr hn
  have hs := (layer_bracket (by norm_num : (0:ℝ)<1) n).1
  obtain ⟨K,hK⟩ := Nat.exists_eq_succ_of_ne_zero (show layer 1 n ≠ 0 by omega)
  rw [hK,Nat.cast_succ,one_mul] at hs
  rw [hK] at herr ⊢
  have ht' := full_lower (K:=K) (by omega) (hN K (by omega)) hs
  have hh : (cap lmCap (K+1):ℝ) ≤ ((K+1:ℕ):ℝ)^2 := by
    exact_mod_cast (show cap lmCap (K+1) ≤ (K+1)^2 by
      have := two_mul_cap_lmCap K
      nlinarith)
  have ha := herr _ hh
  rw [Nat.cast_succ] at ha
  rw [Nat.cast_succ]
  exact ht'.trans (add_le_add_left ha _)

/-- Two terms of the logarithmic count of all interval LM rulers,
including translates, the empty set and singletons. -/
theorem interval_count {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |log (sets n lmCap).card - mainTerm 1 (layer 1 n)| ≤ ε*(layer 1 n:ℝ)^2 := by
  filter_upwards [lm_lower he, interval_upper (by norm_num) lm_upper he] with n hl hu
  rw [abs_le]
  constructor <;> linarith

end RulerInterval
#print axioms RulerInterval.interval_count
