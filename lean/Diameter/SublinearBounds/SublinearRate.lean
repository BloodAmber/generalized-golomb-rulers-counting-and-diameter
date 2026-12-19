import Diameter.SublinearBounds.SublinearSlack
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace Sublinear
open Real Filter Topology

def delay (K : ℕ) := ⌈40*log (K:ℝ)⌉₊

lemma log_sq_small {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    ∀ᶠ K : ℕ in atTop, (log K)^2 ≤ a*(K:ℝ)^p := by
  have h := (isLittleO_log_rpow_atTop (show 0 < p/2 by linarith)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  have hh := h.pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
  filter_upwards [hh.eventually (gt_mem_nhds ha),eventually_ge_atTop 1] with K hK hk
  change (log (K:ℝ)/(K:ℝ)^(p/2))^2 < a at hK
  rw [div_pow,← rpow_mul_natCast (by positivity : 0 ≤ (K:ℝ)),Nat.cast_ofNat,
    show p/2*2=p by ring] at hK
  exact ((div_lt_iff₀ (by positivity : 0 < (K:ℝ)^p)).mp hK).le

lemma delay_estimates (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 3) {p c a η : ℝ} (hp : 0 < p) (hc : 0 < c) (ha : 0 < a) (he : 0 < η) :
    ∀ᶠ K : ℕ in atTop,
      let b := ((r+delay K:ℕ):ℝ)
      b+8*c ≤ a*(K:ℝ)^p ∧
      K * (b*exp (-(log (1+η)*(a*(K:ℝ)^p)/b))) ≤ 1/(K:ℝ)^4 := by
  have hη := log_pos (by linarith : 1 < 1+η)
  have hl : Tendsto (fun K : ℕ => log (K:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1,
    log_sq_small hp (show 0 < a/(44+8*c) by positivity),
    log_sq_small hp (show 0 < log (1+η)*a/264 by positivity),
    log_sq_small (p:=1) (by norm_num) (show (0:ℝ) < 1/44 by norm_num)]
    with K hlog hk h1 h2 h3
  intro b
  have h0 : 0 < (K:ℝ) := by positivity
  have hb : 0 < b := by unfold b; positivity
  have hL : 1 ≤ log (K:ℝ) := hlog
  have hb' : b ≤ 44*log K := by
    unfold b delay
    push_cast
    have hrr : (r:ℝ) ≤ 3 := by exact_mod_cast hr'
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 40*log (K:ℝ))]
  have hs : log K ≤ (log K)^2 := by nlinarith
  rw [rpow_one] at h3
  have hbk : b ≤ K := by linarith
  constructor
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h1
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ (log K)^2 by linarith) hc.le]
  have h6 : 6*log K ≤ log (1+η)*(a*(K:ℝ)^p)/b := by
    rw [le_div_iff₀ hb]
    linarith [mul_le_mul_of_nonneg_right hb' (by linarith : 0 ≤ log K)]
  have he6 : exp (-(6*log K)) = 1/(K:ℝ)^6 := by
    rw [exp_neg,one_div]
    congr 1
    simpa [exp_log h0] using exp_nat_mul (log K) 6
  calc
    _ ≤ (K:ℝ)*(K*exp (-(6*log K))) := mul_le_mul_of_nonneg_left
      (mul_le_mul hbk (exp_le_exp.mpr (neg_le_neg h6)) (exp_pos _).le h0.le) h0.le
    _ = _ := by rw [he6]; field_simp; ring

open Classical Finset RulerWindowTV

theorem short_failure_rate {p c η τ : ℝ} {f : ℕ → ℕ}
    (hp : 0 < p) (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1) (ht : 0 < τ)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    ∀ᶠ K : ℕ in atTop, ∀ s : Settings, s.K = K → 1-s.δ = p →
      τ*K ≤ (s.L:ℝ)+1 → ∀ m : ℕ, (m:ℝ) ≤ (1-4*η)*c*(K:ℝ)^(-s.δ)*s.Z →
      ∑ w ∈ univ.filter (fun w : Fin m → s.Letter => s.shortFailure f w),
        markovPathDist s.chain m w ≤ 1/(K:ℝ)^4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually
    (lt_mem_nhds (show (1-η)*c < c by nlinarith)))
  filter_upwards [delay_estimates 1 le_rfl (by decide) hp hc (show 0 < η*c*τ by positivity) he,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((N:ℝ)/τ))]
    with K hrate hK s hsk hsp hcut m hm
  subst K p
  have hcap (i : s.Letter) : (1-η)*c*(i.val:ℝ)^(1-s.δ) ≤ f i.val := by
    have hl : (s.L:ℝ)+1 ≤ i.val := by exact_mod_cast (mem_Icc.mp i.property).1
    have hi : (N:ℝ) ≤ i.val := by linarith [(div_le_iff₀ ht).mp hK]
    have h : (1-η)*c < (f i.val:ℝ)/(i.val:ℝ)^(1-s.δ) := hN i.val (by exact_mod_cast hi)
    have := (mem_Icc.mp (s.index i)).1
    exact ((lt_div_iff₀ (by positivity)).mp h).le
  refine (s.scaled_singles f (delay s.K) (Nat.le_ceil _) hc he he' ht hcut hm hcap ?_).trans hrate.2
  simpa [add_comm (1:ℝ)] using hrate.1

end Sublinear
#print axioms Sublinear.short_failure_rate
#print axioms Sublinear.delay_estimates
