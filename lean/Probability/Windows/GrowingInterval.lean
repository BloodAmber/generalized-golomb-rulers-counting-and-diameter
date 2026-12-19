import Counting.LowerBounds.AdaptiveScale
import Probability.Windows.IntervalProbability

noncomputable section
namespace RulerInterval
open Real Filter Topology Finset
variable {c ε : ℝ} {f : ℕ → ℕ} {r : ℕ}

def discreteExceptions (n : ℕ) (f : ℕ → ℕ) (c ε : ℝ)
    (u : (Fin r → ℕ) → ℝ) :=
  (sets n f).filter fun A =>
    gaps A < r ∨ ε < |empiricalRaw u (code A).2 - roundedMean (layer c n) u|

theorem flexible_interval (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    ∃ z₀ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z : ℝ, z₀ ≤ z → z ≤ width (layer c n) → ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ min ε 1/400*z →
      ∀ u : (Fin r → ℕ) → ℝ, (∀ w, |u w| ≤ 1) →
      ((discreteExceptions n f c ε u).card:ℝ)/(sets n f).card ≤
        3*exp (-(9*c*(layer c n:ℝ)^2/(4*z^2))) := by
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  obtain ⟨b,hb⟩ := (hpow.eventually (gt_mem_nhds (show 0 < ε/16 by positivity))).exists
  let s := 2*b
  have hs : 4*(3/4:ℝ)^((s+1)/2) ≤ ε/4 := by
    rw [show (s+1)/2=b by unfold s; omega]
    linarith
  refine ⟨max 12 ((s:ℝ)/(ε/400)),?_⟩
  have hK : Tendsto (fun n => (layer c n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (layer_limit hc)
  filter_upwards [adaptive_tail hc hl hu,
    hK.eventually (eventually_ge_atTop 1),hK.eventually (eventually_ge_atTop (8/c))]
    with n htail hk hck z hz0 hzw r hr hr' u hb'
  obtain ⟨hz,hsz⟩ := max_le_iff.mp hz0
  let K := layer c n
  change 1 ≤ (K:ℝ) at hk
  have hck' : 8 ≤ c*K := by
    have h : 8/c ≤ (K:ℝ) := hck
    linarith [(div_le_iff₀ hc).mp h]
  have hp : 0 < z := by linarith
  have ht : 3/z ≤ 1/4 := by rw [div_le_iff₀ hp]; linarith
  obtain ⟨hw,hk2'⟩ := width_ready hk (hz.trans hzw)
  have hk2 := (pow_le_pow_left₀ hp.le hzw 2).trans hk2'
  have hready : 40 ≤ ((3/z)^2/4)*log K := by
    apply hw.trans
    have hw' : 0 < width K := hp.trans_le hzw
    have hlog := log_nonneg hk
    change z ≤ width K at hzw
    gcongr
  have hlen : (r:ℝ) ≤ c/8*(K:ℝ)^2 := by
    have h : (r:ℝ) ≤ 1/400*z := hr'.trans
      (mul_le_mul_of_nonneg_right (by gcongr; exact min_le_right _ _) hp.le)
    nlinarith [mul_le_mul_of_nonneg_right hck' (Nat.cast_nonneg K (α:=ℝ))]
  have hsize : ((s+r:ℕ):ℝ) ≤ ε/200*z := by
    have h : (r:ℝ) ≤ ε/400*z := hr'.trans
      (mul_le_mul_of_nonneg_right (by gcongr; exact min_le_left _ _) hp.le)
    have h' : (s:ℝ)/(ε/400) ≤ z := hsz
    rw [Nat.cast_add]
    linarith [(div_le_iff₀ (by positivity : 0 < ε/400)).mp h']
  have htol := scale_tolerance hk2 hc hk hck' hz he hs hsize
  have hcard := htail _ (by positivity) ht hready r s hr hlen u hb'
  have hsub : discreteExceptions n f c ε u ⊆ rawExceptions n f c s (3/z) u := by
    intro A ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,h.imp_right (fun h' => htol.trans_lt h')⟩
  rw [div_le_iff₀ (sets_pos n f)]
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans (hcard.trans_eq ?_)
  rw [show -(c*((3/z)^2/4))*(layer c n:ℝ)^2 =
      -(9*c*(layer c n:ℝ)^2/(4*z^2)) by ring]
  ring

theorem growing_interval (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r:ℝ) ≤ min ε 1/400*width (layer c n) →
      ∀ u : (Fin r → ℕ) → ℝ, (∀ w, |u w| ≤ 1) →
      ((discreteExceptions n f c ε u).card:ℝ)/(sets n f).card ≤
        3*exp (-(9*c*(layer c n:ℝ)^2/(4*width (layer c n)^2))) := by
  obtain ⟨z₀,h⟩ := flexible_interval hc hl hu he
  filter_upwards [h,(width_top.comp (layer_limit hc)).eventually (eventually_ge_atTop z₀)]
    with n ht hz
  exact ht _ hz le_rfl

lemma empiricalRaw_eq {g : List ℕ} (hr : 1 ≤ r) (hg : r ≤ g.length)
    (u : (Fin r → ℕ) → ℝ) :
    empiricalRaw u g =
      (∑ i ∈ range (g.length-r+1), u (fun j => g[i+j.val]?.getD 0)) /
        ((g.length-r+1:ℕ):ℝ) := by
  have h (l : List ℕ) : cumulative (block r u) l.reverse =
      ∑ i ∈ range (l.length+1-r), u (fun j => l[i+j.val]?.getD 0) := by
    induction l using List.reverseRecOn with
    | nil => simp [cumulative,show 0+1-r=0 by omega]
    | append_singleton l x ih =>
      rw [List.reverse_append,List.reverse_singleton,List.singleton_append,cumulative,ih,
        List.length_append,List.length_singleton]
      by_cases h : r ≤ l.length+1
      · rw [show l.length+1+1-r=(l.length+1-r)+1 by omega,sum_range_succ,add_comm]
        congr 1
        · refine sum_congr rfl fun i hi => ?_
          have := mem_range.mp hi
          congr 1
          funext j
          rw [List.getElem?_append_left (by omega)]
        · simp [block,h]
      · simp [block,h,show l.length+1-r=0 by omega,show l.length+1+1-r=0 by omega]
  rw [empiricalRaw,h,show g.length+1-r=g.length-r+1 by omega]

theorem growing_probability (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) (r : ℕ → ℕ) (hr : ∀ᶠ n in atTop, 1 ≤ r n)
    (hg : Tendsto (fun n => (r n:ℝ)/width (layer c n)) atTop (𝓝 0))
    (u : ∀ n, (Fin (r n) → ℕ) → ℝ) (hb : ∀ n w, |u n w| ≤ 1) :
    Tendsto (fun n => ((discreteExceptions n f c ε (u n)).card:ℝ)/(sets n f).card)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n => c*(layer c n:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (layer_limit hc)).const_mul_atTop hc
  have h := ((tendsto_exp_atTop.comp ht).inv_tendsto_atTop).const_mul 3
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [growing_interval hc hl hu he,hr,
    hg.eventually (gt_mem_nhds (show (0:ℝ) < min ε 1/400 by positivity)),
    (width_top.comp (layer_limit hc)).eventually (eventually_ge_atTop 12),
    (layer_limit hc).eventually (eventually_ge_atTop 1)] with n htail hr' hsmall hz hk
  let K := layer c n
  change 12 ≤ width K at hz
  have hp : 0 < width K := by linarith
  have hk' : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  refine (htail _ hr' ((div_lt_iff₀ hp).mp hsmall).le (u n) (hb n)).trans ?_
  change 3*exp (-(9*c*(K:ℝ)^2/(4*width K^2))) ≤ 3*(exp (c*K))⁻¹
  rw [← exp_neg]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  have ht' := mul_le_mul_of_nonneg_left (width_ready hk' hz).2 (show 0 ≤ c*(K:ℝ) by positivity)
  linarith [show 0 ≤ c*(K:ℝ)^2 by positivity]

end RulerInterval
#print axioms RulerInterval.growing_probability
#print axioms RulerInterval.empiricalRaw_eq
#print axioms RulerInterval.growing_interval
#print axioms RulerInterval.flexible_interval
