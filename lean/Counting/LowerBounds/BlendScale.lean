import Counting.LowerBounds.BlendParameters
import Counting.Interval.IntervalRemainder
import Counting.Relative.IntervalTotal

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

open Filter Topology Greedy

lemma large_scale : ∀ᶠ K : ℕ in atTop,
    1536*161^5*(log K)^6 ≤ (K:ℝ) := by
  have ht := (log_error (by norm_num : (0:ℝ) < 1/6)).pow 6
  rw [zero_pow (by decide : (6:ℕ) ≠ 0)] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by positivity :
    (0:ℝ) < 1/(1536*161^5))),eventually_ge_atTop 1] with K hk h1
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast h1
  change ((log K+1)/(K:ℝ)^((1:ℝ)/6))^6 < 1/(1536*161^5) at hk
  rw [div_pow,← rpow_natCast ((K:ℝ)^((1:ℝ)/6)),← rpow_mul (Nat.cast_nonneg K)] at hk
  norm_num at hk
  have hp : 0 < (K:ℝ) := by linarith
  rw [div_lt_iff₀ hp] at hk
  linarith [pow_le_pow_left₀ (log_nonneg hK) (show log K ≤ log K+1 by linarith) 6]

set_option maxHeartbeats 1500000 in
lemma scale {K n : ℕ} (hl : 125 ≤ log K) (hp : 100 ≤ (K:ℝ))
    (hb : 1536*161^5*(log K)^6 ≤ (K:ℝ))
    (hn : (K:ℝ)^3/3 ≤ n) (hu : (n:ℝ) ≤ ((K:ℝ)+1)^3/3) :
    mainTerm 1 K + (K:ℝ)^2/log K/250 ≤ log (sets n lmCap).card := by
  let r := ⌊(K:ℝ)/(160*log K)⌋₊
  let k := K-r
  have hL : 0 < log K := by linarith
  have hK : 0 < (K:ℝ) := by linarith
  have h1 : 4000000*log K ≤ (K:ℝ) := by
    linarith only [hb,hl,le_self_pow₀ (show 1 ≤ log K by linarith) (by decide : (6:ℕ) ≠ 0)]
  have h2 : (r:ℝ)*(160*log K) ≤ K :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have h3 : (K:ℝ) < ((r:ℝ)+1)*(160*log K) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hlo : (K:ℝ) ≤ (r:ℝ)*(161*log K) := by linarith
  have hr : 100 ≤ r := by
    have : (100:ℝ) ≤ r := le_of_mul_le_mul_right (by linarith : (100:ℝ)*log K ≤ r*log K) hL
    exact_mod_cast this
  have h4 : 20000*r ≤ K := by
    have : (20000:ℝ)*r ≤ K := by linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) r)]
    exact_mod_cast this
  have he : k+r = K := by unfold k; omega
  have hs : 10000*r ≤ k := by omega
  have h5 : (K:ℝ) ≤ 2*k := by exact_mod_cast (show K ≤ 2*k by omega)
  have hk : (100:ℝ) ≤ k := by exact_mod_cast (show 100 ≤ k by omega)
  have hk' : (k:ℝ) ≤ K := by exact_mod_cast (show k ≤ K by omega)
  have hk0 : 0 < (k:ℝ) := by linarith
  have ht : 1536*(K:ℝ)^4*log K ≤ (r:ℝ)^5 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (161*log K)^5)
    linarith only [mul_le_mul_of_nonneg_left hb (pow_nonneg hK.le 4),
      pow_le_pow_left₀ hK.le hlo 5]
  have hd : (K:ℝ) ≤ (r:ℝ)^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (K:ℝ)^3)
    linarith only [ht,mul_le_mul_of_nonneg_left hl (pow_nonneg hK.le 4),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) r)
        (Nat.cast_le.mpr (show r ≤ K by omega)) 3) (sq_nonneg (r:ℝ)),pow_nonneg hK.le 4]
  have hsize : (n:ℝ) ≤ (k:ℝ)^4 := by
    linarith only [hu,pow_le_pow_left₀ (by positivity : 0 ≤ (K:ℝ)+1)
      (show (K:ℝ)+1 ≤ 3*k by linarith) 3,
      mul_le_mul_of_nonneg_right hk (pow_nonneg hk0.le 3),pow_nonneg hk0.le 3]
  have hlog : 1 ≤ log k := by
    rw [le_log_iff_exp_le hk0]
    linarith [exp_one_lt_d9]
  have h6 : 100*(K:ℝ) ≤ 101*k := by exact_mod_cast (show 100*K ≤ 101*k by omega)
  have hw : (r:ℝ)*log K ≤ (k:ℝ)/158 := by linarith
  have ht' := (mul_le_mul_of_nonneg_left (log_le_log hk0 hk')
    (show 0 ≤ 1536*(K:ℝ)^4 by positivity)).trans ht
  have ha := parameters hr hs (by rw [he]; exact hw) (by rw [he]; exact hd)
    (by rw [he]; exact hn) hsize hlog (by rw [he]; exact ht')
  rw [he] at ha
  apply le_trans _ ha
  apply add_le_add_left
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 250),div_le_iff₀ hL]
  linarith only [mul_le_mul_of_nonneg_left hlo hK.le,
    mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ (r:ℝ)*log K),show 0 ≤ (r:ℝ)*k*log K by positivity]


theorem third_order : ∀ᶠ n : ℕ in atTop, let K := layer 1 n
    (K:ℝ)^2/log K/250 ≤ log (sets n lmCap).card - mainTerm 1 K ∧
    log (sets n lmCap).card - mainTerm 1 K ≤ 81*(K:ℝ)^2/log K := by
  have hf : LinearUpper lmCap 1 := by
    refine ⟨0,1,by norm_num,by norm_num,?_⟩
    filter_upwards with i
    simp only [zero_mul,add_zero,one_mul]
    exact Nat.cast_le.mpr (Nat.sub_le i 1)
  have hh := layer_limit one_pos
  have hx := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hh
  filter_upwards [log_remainder one_pos Relative.lower_linear hf,
    hh.eventually large_scale,hx.eventually (eventually_ge_atTop 100),
    (tendsto_log_atTop.comp hx).eventually (eventually_ge_atTop 125)] with n hu hb hp hl
  obtain ⟨ha,hc⟩ := layer_bracket one_pos n
  simp only [one_mul] at ha hc
  have hd := scale hl hp hb ha hc
  dsimp only at hu ⊢
  rw [mul_one] at hu
  exact ⟨by linarith only [hd],(abs_le.mp hu).2⟩

end RulerInterval.Blend
#print axioms RulerInterval.Blend.third_order
#print axioms RulerInterval.Blend.scale
