import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Probability.Windows.RoundedWindow

noncomputable section
open Classical Real Filter Topology RulerEntropy RulerMixing RulerWindowTV Rounding
namespace LMScale

def layer (m K t : ℕ) := t ≤ K ∧ m = K*(K+1)/2+t

lemma layer_limit {m K t : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (h : ∀ᶠ i in atTop, layer (m i) (K i) (t i)) : Tendsto K atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [h,hm.eventually (eventually_ge_atTop (n*(n+1)))] with i hi hn
  obtain ⟨ht,he⟩ := hi
  by_contra! hh
  have : (K i+1)*(K i+2) ≤ n*(n+1) := Nat.mul_le_mul hh (Nat.succ_le_succ hh)
  have : (K i+1)*(K i+2) = K i*(K i+1)+2*K i+2 := by ring
  omega

lemma layer_upper {m K t : ℕ} (hl : layer m K t) (hk : 3 ≤ K) :
    (m:ℝ) ≤ (K:ℝ)^2 := by
  obtain ⟨ht,hm⟩ := hl
  have : K*(K+1)+2*t ≤ 2*K^2 := by nlinarith
  exact_mod_cast (show m ≤ K^2 by omega)

lemma window_scale {m K t r : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (h : ∀ᶠ i in atTop, layer (m i) (K i) (t i))
    (hr : Tendsto (fun i => (r i:ℝ)/(m i:ℝ)^((3:ℝ)/40)) atTop (𝓝 0)) :
    Tendsto (fun i => relativeSize (K i) (r i)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr ?_ ?_
  · refine Eventually.of_forall fun i => ?_
    have hx : 0 < base (K i) := exp_pos _
    unfold relativeSize
    positivity
  filter_upwards [h,(layer_limit hm h).eventually (eventually_ge_atTop 3),
    hm.eventually (eventually_ge_atTop 1)] with i hi hk hm'
  have hk0 : 0 < (K i:ℝ) := by positivity
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  refine (rpow_le_rpow (by positivity) (layer_upper hi hk) (by norm_num : (0:ℝ) ≤ 3/40)).trans_eq ?_
  rw [rpow_def_of_pos (by positivity),log_pow,base,← exp_nat_mul]
  congr 1
  norm_num
  ring

def separation (C : ℝ) (m : ℕ) := ⌈C*log m⌉₊

lemma separation_limit {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {C : ℝ} (hc : 0 < C) :
    Tendsto (fun i => separation C (m i)) atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp hm)).const_mul_atTop hc)

#print axioms window_scale
#print axioms separation_limit

lemma separation_small {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {C : ℝ} (hc : 0 < C) :
    Tendsto (fun i => (separation C (m i):ℝ)/(m i:ℝ)^((3:ℝ)/40)) atTop (𝓝 0) := by
  have hx : Tendsto (fun i => (m i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have h0 : (0:ℝ) < 3/40 := by norm_num
  have h1 := ((isLittleO_log_rpow_atTop h0).tendsto_div_nhds_zero.comp hx).const_mul C
  have h2 := tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop h0).comp hx) (a := (1:ℝ))
  have hu := h1.add h2
  rw [mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun i => by positivity) ?_
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with i hi
  change _ ≤ C*(log (m i)/(m i:ℝ)^((3:ℝ)/40)) + 1/(m i:ℝ)^((3:ℝ)/40)
  rw [← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one
    (mul_nonneg hc.le (log_nonneg (Nat.one_le_cast.mpr hi)))).le (by positivity)

theorem theorem_four {K t m r : ℕ → ℕ} {C : ℝ} (hc : 0 < C)
    (S : ∀ i, Finset (Fin (m i) → Fin (K i+1)))
    (hm : Tendsto m atTop atTop)
    (hr : Tendsto (fun i => (r i:ℝ)/(m i:ℝ)^((3:ℝ)/40)) atTop (𝓝 0))
    (hrm : ∀ i, r i ≤ m i)
    (h : ∀ᶠ i in atTop, layer (m i) (K i) (t i) ∧
      (∀ x ∈ S i, Attains (K i) (t i) x) ∧
      classes (K i) (t i) ⊆ (S i).image (fun x => unoriented (gaps x))) :
    Tendsto (fun i => continuousError (r i) (separation C (m i)) (S i)) atTop (𝓝 0) ∧
    Tendsto (fun i => tv (jointRandWindow (hrm i) (uniformWords (S i)))
      (indepRandWindow (m i) (r i) (target (K i) (r i)))) atTop (𝓝 0) := by
  have hl := h.mono (fun _ hi => hi.1)
  refine rounded_window (t:=t) S (layer_limit hm hl) (separation_limit hm hc)
    (window_scale hm hl (separation_small hm hc)) (window_scale hm hl hr) hrm ?_
  filter_upwards [h] with i hi
  exact ⟨hi.1.1,hi.1.2,hi.2⟩

#print axioms theorem_four
end LMScale
