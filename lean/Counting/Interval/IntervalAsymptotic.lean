import Counting.Interval.IntervalEstimate

namespace RulerInterval
open Filter Topology Real Finset
noncomputable section

def LinearUpper (f : ℕ → ℕ) (c : ℝ) : Prop :=
  ∃ A α : ℝ, 0 ≤ A ∧ 0 < α ∧ ∀ᶠ i : ℕ in atTop, (f i:ℝ) ≤ c*i+A*(i:ℝ)^(1-α)

lemma envelope {f : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (hf : LinearUpper f c) :
    ∃ A α : ℝ, 0 ≤ A ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ K : ℕ, ∀ i ∈ Icc 1 K, (f i:ℝ) ≤ c*i+A*(K:ℝ)^(1-α) := by
  obtain ⟨A,α,ha,hα,hh⟩ := hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  let B := ∑ j ∈ range N, (f j:ℝ)
  have hb : 0 ≤ B := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨A+B,min α 1,by positivity,by positivity,min_le_right _ _,?_⟩
  intro K i hi
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast hl
  have h2 : (i:ℝ) ≤ K := by exact_mod_cast hr
  have he : 0 ≤ 1-min α 1 := sub_nonneg.mpr (min_le_right _ _)
  by_cases hn : N ≤ i
  · refine (hN i hn).trans (add_le_add_left ?_ _)
    exact mul_le_mul (by linarith) ((rpow_le_rpow_of_exponent_le h1
      (sub_le_sub_left (min_le_left α 1) 1)).trans
        (rpow_le_rpow (by positivity) h2 he)) (by positivity) (by positivity)
  · have hB : (f i:ℝ) ≤ B := single_le_sum (f:=fun j => (f j:ℝ))
      (fun _ _ => Nat.cast_nonneg _) (mem_range.mpr (by omega : i<N))
    have ht := one_le_rpow (h1.trans h2) he
    linarith [le_mul_of_one_le_right (show 0 ≤ A+B by positivity) ht,
      mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) i)]

lemma log_error {α : ℝ} (ha : 0 < α) :
    Tendsto (fun k : ℕ => (log k + 1)/(k:ℝ)^α) atTop (𝓝 0) := by
  have hl := (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  have hu := ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  simpa [Function.comp_def,add_div,one_div] using hl.add hu

lemma error_small {c A α ε : ℝ} (ha : 0 < α) (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop,
      (4*c+10+A*(K:ℝ)^(1-α))*K*(log K+1) ≤ ε*(K:ℝ)^2 := by
  have hh := ((log_error (by norm_num : (0:ℝ)<1)).const_mul (4*c+10)).add
    ((log_error ha).const_mul A)
  simp only [rpow_one,mul_zero,add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds he),eventually_ge_atTop 1] with K hk h1
  have hK : 0 < (K:ℝ) := by positivity
  have hu := mul_le_mul_of_nonneg_right hk.le (sq_nonneg (K:ℝ))
  rw [rpow_sub hK,rpow_one]
  apply le_trans _ hu
  exact le_of_eq (by field_simp; ring)

theorem interval_upper_K {c ε : ℝ} {f : ℕ → ℕ}
    (hc : 0 < c) (hf : LinearUpper f c) (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, (n:ℝ) ≤ c*((K:ℝ)+1)^3/3 →
      log (sets n f).card ≤ mainTerm c K + ε*(K:ℝ)^2 := by
  obtain ⟨A,α,ha,hα,_,hcap⟩ := envelope hc hf
  let δ := min (ε/(4*c)) 1
  have hd : 0 < δ := by unfold δ; positivity
  have hu : 2*c*δ ≤ ε/2 := by
    have ht : δ ≤ ε/(4*c) := min_le_left _ _
    linarith [(le_div_iff₀ (by positivity : (0:ℝ)<4*c)).mp ht]
  filter_upwards [eventually_ready hd (min_le_right _ _),
    error_small (c:=c) (A:=A) hα (half_pos he),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max 3 (3*c)))]
    with K hready herr hk
  intro n hn
  change max 3 (3*c) ≤ (K:ℝ) at hk
  obtain ⟨h3,hc'⟩ := max_le_iff.mp hk
  have hsize : (n:ℝ) ≤ (K:ℝ)^4 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ (K:ℝ)+1 by positivity)
      (show (K:ℝ)+1 ≤ 2*K by linarith) 3
    linarith [mul_le_mul_of_nonneg_left hh hc.le,
      mul_le_mul_of_nonneg_right hc' (pow_nonneg (Nat.cast_nonneg (α:=ℝ) K) 3),
      show 0 ≤ c*(K:ℝ)^3 by positivity]
  apply (hready.estimate hc.le (by positivity) (hcap K) h3 hsize hn).trans
  linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (K:ℝ))]

end
end RulerInterval
#print axioms RulerInterval.interval_upper_K
