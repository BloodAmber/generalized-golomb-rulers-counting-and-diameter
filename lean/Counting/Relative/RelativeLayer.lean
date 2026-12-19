import Counting.Relative.RelativeFiber

noncomputable section
namespace RulerInterval.Relative
open Finset Real Greedy LMScale Filter
variable {K t m : ℕ}

lemma inventory_size (hk : 3 ≤ K) (ht : t ≤ K) (hm : m = K*(K+1)/2+t) :
    K ≤ m ∧ (K:ℝ)^2 ≤ 2*m ∧ (m:ℝ)+1 ≤ (K:ℝ)^2/2+4*K := by
  have h : K^2+1 ≤ K*(K+1) := by nlinarith
  have h1 : 2*K ≤ K*(K+1) := by nlinarith
  have h2 : 2*(m+1) ≤ K^2+8*K := by
    have : K*(K+1)+2*K+2 ≤ K^2+8*K := by nlinarith
    omega
  refine ⟨by omega,by exact_mod_cast (show K^2 ≤ 2*m by omega),?_⟩
  have h3 : 2*((m:ℝ)+1) ≤ (K:ℝ)^2+8*K := by exact_mod_cast h2
  linarith

lemma span_size (hk : 100000 ≤ K) (ht : t ≤ K) :
    ((greedySum lmCap (K+1) t + 1 : ℕ):ℝ) ≤ (K:ℝ)^3/2 := by
  have h1 : K*K*100000 ≤ K*K*K := Nat.mul_le_mul_left _ hk
  have h2 : K*100000 ≤ K*K := Nat.mul_le_mul_left _ hk
  have h3 := Nat.mul_le_mul_right (K+2) ht
  have hb : 2*(greedySum lmCap (K+1) t + 1) ≤ K^3 := by
    rw [greedySum_lmCap_eq]
    have hf := Nat.div_mul_le_self (K*(K+1)*(K+2)) 3
    linarith
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  exact_mod_cast hb

lemma small_error :
    ∀ᶠ m : ℕ in atTop, 120*(m:ℝ)^((37:ℝ)/40) ≤ (m:ℝ)/2 := by
  have hh := (tendsto_rpow_atTop (show (0:ℝ)<3/40 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh.eventually (eventually_ge_atTop 240),eventually_gt_atTop 0] with m hm hp
  change 240 ≤ (m:ℝ)^((3:ℝ)/40) at hm
  have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ (m:ℝ)^((37:ℝ)/40) by positivity)
  rw [← rpow_add (by positivity),show (3:ℝ)/40+37/40=1 by norm_num,rpow_one] at h
  linarith

lemma abundant (hk : 30 ≤ K) (ht : t ≤ K) (hl : 12000000 ≤ log K)
    (hm : m = K*(K+1)/2+t) (he : 120*(m:ℝ)^((37:ℝ)/40) ≤ (m:ℝ)/2) :
    let a := LMTransfer.N m (greedySum lmCap (K+1) t)
    0 < a ∧ (K:ℝ)^2/2*(log K-1) ≤ log a := by
  intro a
  obtain ⟨_,hp,hb⟩ := count_layer ht hk hl hm
  rw [identify ht hk hl hm,Set.ncard_coe_Finset] at hp hb
  have ha : a = 2*(classes K t).card := by
    unfold a
    rw [hm,LMTransfer.size,LMTransfer.greedy_layer,
        List.toFinset_card_of_nodup (ExactRuler.no_duplicates _ _ _),free_count (by omega)]
  refine ⟨by omega,?_⟩
  have hs := (inventory_size (by omega) ht hm).2.1
  have hlog := log_le_log (show 0 < (K:ℝ)^2 by positivity) hs
  rw [log_pow,Nat.cast_ofNat] at hlog
  have hlow := (abs_le.mp hb).1
  unfold leading at hlow
  have hle := log_le_log (Nat.cast_pos.mpr hp)
    (Nat.cast_le.mpr (show (classes K t).card ≤ a by omega))
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) m),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ log K - 1 by linarith)]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.abundant
#print axioms RulerInterval.Relative.span_size
