import Probability.Windows.Typical

noncomputable section
open Classical Real Filter Topology LMScale Finset
namespace Marks

lemma extra_cost {K m r s : ℕ} (hr : 1 ≤ r) (hrm : 2*r ≤ m)
    {d : ℝ} (hd : 0 < d) :
    2*allowance K m r s (d^2/(1+s)*m/r) ≤
      2*allowance K m r s (budget K)+2*d := by
  let N := ((m-r+1:ℕ):ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hr' : (1:ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hm : (m:ℝ) ≤ 2*N := by unfold N; exact_mod_cast (show m ≤ 2*(m-r+1) by omega)
  have h1 : ((r+s:ℕ):ℝ) ≤ (1+s)*(r:ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) s]
  have h2 : ((r+s:ℕ):ℝ)*(d^2/(1+s)*m/r)/(2*N) ≤ d^2 := by
    calc
      _ ≤ (1+s)*(r:ℝ)*(d^2/(1+s)*(2*N)/r)/(2*N) := by gcongr
      _ = _ := by field_simp
  let L := fun z : ℝ => ((r+s:ℕ):ℝ)*(40*base K^222+z)/(2*N)
  have hx : 0 < base K := exp_pos _
  have hb : 0 ≤ budget K := by unfold budget; positivity
  have h3 : L (d^2/(1+s)*m/r) ≤ L (budget K) + d^2 := by
    have h4 : 0 ≤ ((r+s:ℕ):ℝ)*budget K/(2*N) := by positivity
    unfold L
    simp only [div_eq_mul_inv] at h2 h4 ⊢
    linarith only [h2,h4]
  have h4 : 0 ≤ L (budget K) := by unfold L; positivity
  have h5 : √(L (d^2/(1+s)*m/r)) ≤ √(L (budget K)) + d := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt h4,mul_nonneg (Real.sqrt_nonneg (L (budget K))) hd.le]⟩
  unfold allowance
  unfold L N at h5
  linarith only [h5]

lemma fixed_limit (s : ℕ) (r : ℕ → ℕ)
    (hr : Tendsto (fun m => (r m:ℝ)/(m:ℝ)^((3:ℝ)/40)) atTop (𝓝 0)) :
    Tendsto (fun m => tolerance (index m) (r m) s) atTop
      (𝓝 (4*(3/4:ℝ)^(s/2))) := by
  have hl : ∀ᶠ m in atTop, layer m (index m) (extra m) := Eventually.of_forall decomposition
  have h1 := window_scale (m:=id) tendsto_id hl hr
  have h2 : Tendsto (fun m => relativeSize (index m) s) atTop (𝓝 0) :=
    window_scale (m:=id) (r:=fun _ => s) tendsto_id hl
      (tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop
        (by norm_num : (0:ℝ) < 3/40)).comp tendsto_natCast_atTop_atTop))
  have h3 := (h2.add ((h1.add h2).const_mul (80:ℝ)).sqrt).add_const ((3/4:ℝ)^(s/2))
  have h4 := round_limit index_limit h1
  simpa [tolerance,windowBound] using (h3.const_mul (4:ℝ)).add (h4.const_mul (2:ℝ))

#print axioms extra_cost
#print axioms fixed_limit

theorem exponential_windows {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ → ℕ, (∀ᶠ m in atTop, 1 ≤ r m) →
      Tendsto (fun m => (r m:ℝ)/(m:ℝ)^((3:ℝ)/40)) atTop (𝓝 0) →
      ∀ᶠ m in atTop, ∃ hrm : r m ≤ m,
        ∀ pick : Rule, (∀ A ∈ rulers m, pick A ∈ A) →
        ∀ f : Test m (r m) (Fin (index m+1)), (∀ w, |f w| ≤ 1) →
        let S := sample m pick
        ((S.filter (fun x => ε < |empirical hrm f x - forecast f|)).card:ℝ)
          ≤ 2*(S.card*exp (-(c*m/r m))) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop 1).and
    (hpow.eventually (gt_mem_nhds (show 0 < ε/8 by positivity)))).exists
  let s := 2*n
  let d := ε/4
  have hd : 0 < d := by unfold d; positivity
  have hs : 1 ≤ s := by unfold s; omega
  have ht : 4*(3/4:ℝ)^(s/2) < ε/2 := by
    rw [show s/2 = n by unfold s; omega]
    change (3/4:ℝ)^n < ε/8 at hn'
    linarith
  refine ⟨d^2/(1+s),by positivity,?_⟩
  intro r hpos hr
  have htol := (fixed_limit s r hr).eventually (gt_mem_nhds ht)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp index_limit)
  have h1 := window_scale (m:=id) (K:=index) (t:=extra) tendsto_id
    (Eventually.of_forall decomposition) hr
  filter_upwards [htol,index_limit.eventually (eventually_ge_atTop 30),hpos,
    hlog.eventually (eventually_ge_atTop 12000000),
    h1.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))] with m htol' hk hpos' hl hrel
  change 12000000 ≤ log (index m) at hl
  have h := decomposition m
  have hsmall : 2*r m ≤ m := by
    have hx : 1 ≤ base (index m) := by nlinarith [base_large (index m) hl]
    have hk' := (pow_le_pow_right₀ hx (by decide : 18 ≤ 120)).trans_eq
      (base_pow (index m) (by omega))
    have hr' : r m ≤ index m := by
      unfold relativeSize at hrel
      exact_mod_cast (div_le_one (by positivity)).mp hrel |>.trans hk'
    have := h.2
    have : 4*index m ≤ index m*(index m+1) := by nlinarith
    omega
  have hrm : r m ≤ m := by omega
  refine ⟨hrm,?_⟩
  intro pick hp f hf
  have h2 := empirical_tail h.1 hk hl h.2 hs hrm (chosen_attain h)
    (chosen_covers h hk hl hp) f hf (d^2/(1+s)*m/r m)
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans h2
  intro x hx
  obtain ⟨hx,hbad⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,lt_of_le_of_lt ?_ hbad⟩
  change tolerance (index m) (r m) s < ε/2 at htol'
  refine (extra_cost (K:=index m) (s:=s) hpos' hsmall hd).trans ?_
  unfold d
  linarith [enough h hk hrel s]

#print axioms exponential_windows
end Marks
