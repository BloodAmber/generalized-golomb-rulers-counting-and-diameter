import Counting.Optimal.RowEntropy

noncomputable section
open Classical Finset TourFiber Greedy LMGraph Real RulerEntropy
namespace LMScale

lemma combine_credit {a b c d e k m u v w : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hk : 0 < k)
    (h : a*b ≤ 8*k^2*(e*(c*d))) (hu : m-u-v ≤ log a-log c-log d)
    (hw : w-log b ≤ m+4*k+3) :
    0 < e ∧ w-log e ≤ 4*k+3+log 8+2*log k+u+v := by
  have he : 0 < e := by
    by_contra! hn
    have ht := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 8*k^2 by positivity)
      (mul_nonpos_of_nonpos_of_nonneg hn (mul_pos hc hd).le)
    exact (not_le_of_gt (mul_pos ha hb)) (h.trans ht)
  have hh := log_le_log (mul_pos ha hb) h
  rw [log_mul ha.ne' hb.ne',log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_mul he.ne' (by positivity),
    log_mul hc.ne' hd.ne'] at hh
  norm_num at hh
  exact ⟨he,by linarith⟩

lemma finite_gap {K t : ℕ} (ht : t ≤ K) {z : ℕ} (hz : (spacious K t).card ≤ 2*z) (m : ℕ) [NeZero m]
    (hm : m = K*(K+1)/2+t) (h30 : 30 ≤ K) (hl : 12000000 ≤ log K) :
    0 < (z : ℝ) ∧
    log (denom K t)-log (z : ℝ) ≤ 4*K+3+log 8+2*log K+
    m*(2*(1+log (blocks K))/blocks K)+((K:ℝ)+1)*(cutoff K+4*(blocks K:ℝ)+3) := by
  have hK : 2 ≤ K := by omega
  have hx : 100000 ≤ base K := by nlinarith [base_large K hl]
  have hb : 0 < blocks K := Nat.floor_pos.mpr (one_le_pow₀ (by linarith))
  let N := Rectangles.network (graph hK t (blocks K) (cutoff K)) m
  have hh : ways N.col * ways N.src ≤ 8*K^2 *
      (z * (ways N.outColor * ways N.inColor)) := by
    refine (count_spacious hK ht m hm h30 hl).trans ?_
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hz)).trans_eq (by ring)
  refine combine_credit (ways_pos _) (ways_pos _) (ways_pos _) (ways_pos _)
    (Nat.cast_pos.mpr (by omega : 0 < K)) ?_
    (block_total hK t (blocks K) (cutoff K) m ht hm hb)
    (ref_over_rows hK ht (blocks K) (cutoff K) m hm)
  exact_mod_cast hh

#print axioms finite_gap

lemma scale_error {x k m b u : ℝ} (hx : 100000 ≤ x) (hk : x^120 = k)
    (hl : log k ≤ x) (hm : m ≤ k^2) (hm0 : 0 ≤ m)
    (hb : x^48/2 ≤ b) (hb' : b ≤ x^48) (hu : u ≤ x^102) :
    4*k+3+log 8+2*log k+m*(2*(1+log b)/b)+(k+1)*(u+4*b+3) ≤ 40*x^222 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hk1 : 1 ≤ k := hk ▸ one_le_pow₀ hx1
  have hbk : b ≤ k := hb'.trans ((pow_le_pow_right₀ hx1 (by decide : 48 ≤ 120)).trans_eq hk)
  have h1 : 2*(1+log b)/b ≤ 4*x/(x^48/2) := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) hb
    linarith [log_le_log hb0 hbk]
  have h2 : m*(2*(1+log b)/b) ≤ 8*x^193 := by
    calc
      _ ≤ m*(4*x/(x^48/2)) := mul_le_mul_of_nonneg_left h1 hm0
      _ ≤ k^2*(4*x/(x^48/2)) := by gcongr
      _ = _ := by rw [← hk]; field_simp; ring
  have h3 : (k+1)*(u+4*b+3) ≤ 16*x^222 := by
    have ha : u+4*b+3 ≤ 8*x^102 := by
      linarith [one_le_pow₀ (n:=102) hx1,pow_le_pow_right₀ hx1 (by decide : 48 ≤ 102)]
    calc
      _ ≤ (k+1)*(8*x^102) := mul_le_mul_of_nonneg_left ha (by linarith)
      _ ≤ (2*k)*(8*x^102) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [← hk]; ring
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),
    pow_le_pow_right₀ hx1 (by decide : 193 ≤ 222),
    pow_le_pow_right₀ hx1 (by decide : 120 ≤ 222),
    le_self_pow₀ hx1 (by decide : (222:ℕ) ≠ 0)]

#print axioms scale_error

theorem spacious_entropy {K t : ℕ} (ht : t ≤ K) {z : ℕ} (hz : (spacious K t).card ≤ 2*z) (h30 : 30 ≤ K) (hl : 12000000 ≤ log K) :
    0 < (z : ℝ) ∧
    log (denom K t)-log (z : ℝ) ≤ (40*base K^222) := by
  let m := K*(K+1)/2+t
  have hm : 0 < m ∧ m ≤ K^2 := by
    unfold m
    have : 2*K ≤ K*(K+1) := by nlinarith
    have : K*(K+1)+2*t ≤ 2*K^2 := by nlinarith
    omega
  letI : NeZero m := ⟨hm.1.ne'⟩
  obtain ⟨hp,hg⟩ := finite_gap ht hz m rfl h30 hl
  have hx : 100000 ≤ base K := by nlinarith [base_large K hl]
  have hx0 : 0 < base K := by linarith
  refine ⟨hp,hg.trans ?_⟩
  exact scale_error hx (base_pow K (by omega)) (by nlinarith [base_large K hl])
    (by exact_mod_cast hm.2) (by positivity) (floor_big hx 48 (by decide))
    (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))

theorem entropy_gap {K t : ℕ} (ht : t ≤ K) (h30 : 30 ≤ K) (hl : 12000000 ≤ log K) :
    0 < ((classes K t).card : ℝ) ∧
    log (denom K t)-log ((classes K t).card : ℝ) ∈ Set.Icc 0 (40*base K^222) := by
  obtain ⟨hp,hu⟩ := spacious_entropy ht ((spacious_le K t).trans (twice K t)) h30 hl
  exact ⟨hp,sub_nonneg.mpr (log_le_log hp (class_upper K t)),hu⟩

#print axioms spacious_entropy
#print axioms entropy_gap
end LMScale
