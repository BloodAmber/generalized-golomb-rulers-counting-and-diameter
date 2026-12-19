import Probability.Windows.OrientationRule
import Counting.Optimal.Subfamily

noncomputable section
open Classical Real Filter Topology LMScale Finset
namespace Marks

def budget (K : ℕ) := 40*base K^222
def tolerance (K r s : ℕ) := 4*windowBound K r s + 2*(6*r/((K:ℝ)+1))

lemma enough {K m t r : ℕ} (h : layer m K t) (hk : 30 ≤ K)
    (hr : relativeSize K r ≤ 1) (s : ℕ) :
    2*allowance K m r s (budget K) ≤ tolerance K r s := by
  have h0 : 0 < base K := exp_pos _
  have hk0 : (1:ℝ) ≤ K := Nat.one_le_cast.mpr (by omega)
  have hx : 1 ≤ base K := one_le_exp (div_nonneg (log_nonneg hk0) (by norm_num))
  have hp := base_pow K (by omega)
  have hk' := (pow_le_pow_right₀ hx (by decide : 18 ≤ 120)).trans_eq hp
  have hr' : r ≤ K := by
    unfold relativeSize at hr
    exact_mod_cast (div_le_one (by positivity)).mp hr |>.trans hk'
  obtain ⟨ht,hm⟩ := h
  have hm' : 2*K ≤ m := by
    have : 4*K ≤ K*(K+1) := by nlinarith
    omega
  let N : ℝ := ((m-r+1:ℕ):ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hd : base K^18 ≤ N := hk'.trans (Nat.cast_le.mpr (by omega))
  have h4 : base K^240 ≤ 4*N := by
    rw [show 240 = 120*2 by decide,pow_mul,hp]
    have : K^2+1 ≤ K*(K+1) := by nlinarith
    unfold N
    exact_mod_cast (show K^2 ≤ 4*(m-r+1) by omega)
  have h1 : (s:ℝ)/N ≤ relativeSize K s :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hd
  have hb : (40*base K^222+budget K)/(2*N) ≤ 320/base K^18 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    unfold budget
    rw [show (40*base K^222 + 40*base K^222)*base K^18 = 80*base K^240 by ring]
    linarith
  have hsq : √(((r+s:ℕ):ℝ)*(40*base K^222+budget K)/(2*N)) ≤
      2*√(80*(relativeSize K r + relativeSize K s)) := by
    have he (z : ℝ) : 2*√z = √((2:ℝ)^2*z) := by
      rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
    rw [he]
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans_eq ?_
    unfold relativeSize
    push_cast
    ring
  have h2 : 0 ≤ relativeSize K s := by unfold relativeSize; positivity
  have h3 : 0 ≤ (3/4:ℝ)^(s/2) := by positivity
  unfold allowance tolerance windowBound
  unfold N at h1 hsq
  linarith only [h1,h2,h3,hsq]

#print axioms enough

lemma index_limit : Tendsto index atTop atTop :=
  layer_limit (t:=extra) tendsto_id (Eventually.of_forall decomposition)

lemma budget_limit : Tendsto (fun m => budget (index m)) atTop atTop := by
  have hx : Tendsto (fun m => base (index m)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp index_limit)).atTop_div_const (by norm_num : (0:ℝ) < 120))
  exact ((tendsto_pow_atTop (by decide : 222 ≠ 0)).comp hx).const_mul_atTop (by norm_num : (0:ℝ) < 40)

theorem typical_windows {C : ℝ} (hc : 0 < C)
    (r : ℕ → ℕ) (hrm : ∀ m, r m ≤ m)
    (hr : Tendsto (fun m => (r m:ℝ)/(m:ℝ)^((3:ℝ)/40)) atTop (𝓝 0)) :
    Tendsto (fun m => tolerance (index m) (r m) (separation C m)) atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, ∀ pick : Rule, (∀ A ∈ rulers m, pick A ∈ A) →
      ∀ f : Test m (r m) (Fin (index m+1)), (∀ w, |f w| ≤ 1) →
      let S := sample m pick
      ((S.filter (fun x => tolerance (index m) (r m) (separation C m) <
        |empirical (hrm m) f x - forecast f|)).card:ℝ)
        ≤ 2*(S.card*exp (-budget (index m))) := by
  have hl : ∀ᶠ m in atTop, layer m (index m) (extra m) := Eventually.of_forall decomposition
  have h1 := window_scale (m:=id) tendsto_id hl hr
  have h2 := window_scale (m:=id) tendsto_id hl (separation_small tendsto_id hc)
  have h3 := separation_limit (m:=id) tendsto_id hc
  constructor
  · have hb := bound_limit h3 h2 h1
    simpa [tolerance] using (hb.const_mul (4:ℝ)).add ((round_limit index_limit h1).const_mul (2:ℝ))
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp index_limit)
  filter_upwards [index_limit.eventually (eventually_ge_atTop 30),
    hlog.eventually (eventually_ge_atTop 12000000),h3.eventually (eventually_ge_atTop 1),
    h1.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))] with m hk hlg hs hr'
  intro pick hp f hf
  have dh := decomposition m
  have hh := empirical_tail dh.1 hk hlg dh.2 hs (hrm m) (chosen_attain dh)
    (chosen_covers dh hk hlg hp) f hf (budget (index m))
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hh
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,(enough dh hk hr' _).trans_lt he⟩

#print axioms budget_limit
#print axioms typical_windows
end Marks
