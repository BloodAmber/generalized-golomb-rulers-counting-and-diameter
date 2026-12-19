import Probability.Windows.OptimalWindow

noncomputable section
open Classical Greedy Real RulerEntropy RulerMixing RulerWindowTV Filter Topology
namespace LMScale

lemma window_nonneg {m K : ℕ} (r s : ℕ) (S : Finset (Fin m → Fin (K+1))) :
    0 ≤ windowError r s S := by
  unfold windowError
  refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
  unfold condWindowTVToTarget
  split
  · refine Finset.sum_nonneg fun u _ => mul_nonneg ?_ (tv_nonneg _ _)
    exact pushforward_nonneg _ (fun x => by split <;> positivity) u
  · exact zero_le_one

def relativeSize (K r : ℕ) := (r:ℝ)/base K^18

def windowBound (K r s : ℕ) := relativeSize K s +
  √(80*(relativeSize K r + relativeSize K s)) + (3/4:ℝ)^(s/2)

lemma bound_limit {K r s : ℕ → ℕ}
    (hs : Tendsto s atTop atTop)
    (hb : Tendsto (fun i => relativeSize (K i) (s i)) atTop (𝓝 0))
    (hr : Tendsto (fun i => relativeSize (K i) (r i)) atTop (𝓝 0)) :
    Tendsto (fun i => windowBound (K i) (r i) (s i)) atTop (𝓝 0) := by
  have h2 := ((hr.add hb).const_mul (80:ℝ)).sqrt
  have hdiv : Tendsto (fun i => s i / 2) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [hs.eventually (eventually_ge_atTop (2*n))] with i hi
    omega
  have h3 := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).comp
    hdiv
  simpa [Function.comp_def, windowBound] using (hb.add h2).add h3

lemma window_bound {K t m r s : ℕ} (ht : t ≤ K) (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hm : m = K*(K+1)/2+t) {S : Finset (Fin m → Fin (K+1))}
    (ha : ∀ x ∈ S, Attains K t x)
    (hc : classes K t ⊆ S.image (fun x => unoriented (gaps x)))
    (hs : 1 ≤ s) (hr : relativeSize K r ≤ 1) :
    windowError r s S ≤ windowBound K r s := by
  have hx : 1 ≤ base K := by nlinarith [base_large K hl]
  have hx0 : 0 < base K := by linarith
  have hk' : base K^18 ≤ (K:ℝ) :=
    (pow_le_pow_right₀ hx (by decide : 18 ≤ 120)).trans_eq (base_pow K (by omega))
  have hr' : r ≤ K := by
    unfold relativeSize at hr
    exact_mod_cast (div_le_one (by positivity)).mp hr |>.trans hk'
  have hm' : 2*K ≤ m := by
    have : 4*K ≤ K*(K+1) := by nlinarith
    omega
  have hd : base K^18 ≤ ((m-r+1:ℕ):ℝ) := hk'.trans (Nat.cast_le.mpr (by omega))
  refine (optimal_window ht hk hl hm ha hc hs (by omega)).trans ?_
  unfold windowBound relativeSize
  rw [Nat.cast_add r s,← add_div,mul_div_assoc]
  have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) s)
    (show 0 < base K^18 by positivity) hd
  exact add_le_add (add_le_add h1 le_rfl) le_rfl

#print axioms window_bound

theorem growing_window {K t m r s : ℕ → ℕ}
    (S : ∀ i, Finset (Fin (m i) → Fin (K i+1)))
    (hK : Tendsto K atTop atTop)
    (hs : Tendsto s atTop atTop)
    (hb : Tendsto (fun i => relativeSize (K i) (s i)) atTop (𝓝 0))
    (hr : Tendsto (fun i => relativeSize (K i) (r i)) atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, t i ≤ K i ∧ m i = K i*(K i+1)/2+t i ∧
      (∀ x ∈ S i, Attains (K i) (t i) x) ∧
      classes (K i) (t i) ⊆ (S i).image (fun x => unoriented (gaps x))) :
    Tendsto (fun i => windowError (r i) (s i) (S i)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (bound_limit hs hb hr) (Eventually.of_forall fun i => window_nonneg _ _ _) ?_
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)
  filter_upwards [h,hK.eventually (eventually_ge_atTop 30),
    hlog.eventually (eventually_ge_atTop 12000000),
    hs.eventually (eventually_ge_atTop 1), hr.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))] with i hi hk hl hs' hr'
  exact window_bound hi.1 hk hl hi.2.1 hi.2.2.1 hi.2.2.2 hs' hr'

#print axioms growing_window
end LMScale
