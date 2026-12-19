import Counting.Optimal.MainTerm
import Counting.Optimal.EntropyGap

noncomputable section
open Classical Greedy Real RulerEntropy ExactRuler
namespace LMScale

def minima (m : ℕ) : Set (Finset (List ℕ)) :=
  unoriented '' {g | Minimal lmCap m g}

lemma identify {K t m : ℕ} (ht : t ≤ K) (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hm : m = K*(K+1)/2+t) : minima m = ↑(classes K t) := by
  have h := (entropy_gap ht hk hl).1
  have hne : 0 < (good lmCap (K+1) t).length := by
    by_contra! hn
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simp [classes,he] at h
  rw [hm,← cap_lmCap_eq]
  ext a
  simp [minima, classes, mem_minimal lmCap (K+1) t hne]

lemma scale_power {K m : ℕ} (hk : 0 < K) (hm : K^2 ≤ 2*m) :
    base K^222 ≤ 2*(m:ℝ)^((37:ℝ)/40) := by
  have hk0 : 0 < (K:ℝ) := by positivity
  have he : base K^222 = ((K:ℝ)^2)^((37:ℝ)/40) := by
    rw [rpow_def_of_pos (by positivity),log_pow,base,← exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [he]
  calc
    _ ≤ (2*(m:ℝ))^((37:ℝ)/40) :=
      rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by norm_num)
    _ ≤ _ := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
      exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le (by norm_num)
        (by norm_num)) (by positivity)

theorem count_layer {K t m : ℕ} (ht : t ≤ K) (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hm : m = K*(K+1)/2+t) :
    (minima m).Finite ∧ 0 < (minima m).ncard ∧
    |log ((minima m).ncard : ℝ)-leading m| ≤ 120*(m:ℝ)^((37:ℝ)/40) := by
  rw [identify ht hk hl hm,Set.ncard_coe_Finset]
  obtain ⟨hp,h1,h2⟩ := entropy_gap ht hk hl
  refine ⟨Finset.finite_toSet _,Nat.cast_pos.mp hp,?_⟩
  have hx := base_large K hl
  have hx1 : 1 ≤ base K := by nlinarith
  have h3 : 10*K*(log K+1) ≤ 20*base K^222 := by
    have hh : log K+1 ≤ 2*base K := by nlinarith
    calc
      _ ≤ 10*K*(2*base K) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = 20*base K^121 := by rw [← base_pow K (by omega)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by decide)) (by norm_num)
  have h4 := scale_power (show 0 < K by omega) (show K^2 ≤ 2*m by
    rw [hm]; have : K^2+1 ≤ K*(K+1) := by nlinarith
    omega)
  have hd := abs_le.mp (denom_bounds hk ht hm)
  rw [abs_le]
  constructor <;> linarith

#print axioms count_layer

lemma layer_exists (m : ℕ) : ∃ K t : ℕ, t ≤ K ∧ m = K*(K+1)/2+t := by
  induction m with
  | zero => exact ⟨0,0,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨K,t,ht,hm⟩ := ih
    by_cases h : t < K
    · exact ⟨K,t+1,h,by omega⟩
    · refine ⟨K+1,0,by omega,?_⟩
      rw [show (K+1)*(K+1+1) = K*(K+1)+2*(K+1) by ring]
      omega

open Filter in
theorem optimal_count : ∀ᶠ m : ℕ in atTop,
    (minima m).Finite ∧ 0 < (minima m).ncard ∧
    |log ((minima m).ncard : ℝ)-(m:ℝ)/2*(log (2*m:ℝ)-1)| ≤
      120*(m:ℝ)^((37:ℝ)/40) := by
  obtain ⟨B,hB⟩ := exists_nat_gt (exp 12000000)
  let N := B+30
  filter_upwards [eventually_ge_atTop (N*(N+1))] with m h
  obtain ⟨K,t,ht,hm⟩ := layer_exists m
  have hNK : N ≤ K := by
    by_contra! hh
    have : (K+1)*(K+2) ≤ N*(N+1) := Nat.mul_le_mul hh (Nat.succ_le_succ hh)
    have : (K+1)*(K+2) = K*(K+1)+2*K+2 := by ring
    omega
  have hk : 30 ≤ K := by unfold N at hNK; omega
  have hl : 12000000 ≤ log K := (le_log_iff_exp_le (by positivity)).mpr
    (hB.le.trans (Nat.cast_le.mpr (by unfold N at hNK; omega)))
  exact count_layer ht hk hl hm

#print axioms optimal_count
end LMScale
