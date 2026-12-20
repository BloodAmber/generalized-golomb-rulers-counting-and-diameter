import Counting.LowerBounds.CriticalOpen

noncomputable section
namespace RulerInterval.Critical
open Filter Real Layers.Scale MarkTilt
open scoped Topology

/-- A finite sublevel of the rate with value infinity on negative arguments. -/
lemma compact_rate (v : ℝ) : IsCompact {x : ℝ | 0 ≤ x ∧ rateFn x ≤ v} := by
  have hc : Continuous rateFn := by unfold rateFn; fun_prop
  apply (isCompact_Icc (a:=(0:ℝ)) (b:=2*v+2*(π^2/6))).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_id).inter (isClosed_le hc continuous_const)
  intro x hx
  obtain ⟨hp,hr⟩ := hx
  refine ⟨hp,?_⟩
  unfold rateFn at hr
  nlinarith [Real.sq_sqrt hp,Real.sq_sqrt (by positivity : 0 ≤ π^2/6),
    sq_nonneg (√x-2*√(π^2/6))]

lemma speed : Tendsto (fun n => size (layer 1 n)) atTop atTop := by
  apply Tendsto.comp (g:=size) _ (layer_limit one_pos)
  apply tendsto_atTop_mono' _ _ (unit_limit 1)
  filter_upwards [positive,eventually_ge_atTop 1] with K hk hK
  unfold unit size
  rw [pow_one]
  exact div_le_div_of_nonneg_right (le_self_pow₀ (Nat.one_le_cast.mpr hK) (by decide)) hk.2.le

def probability (f : ℕ → ℕ) (s : ℝ) (n : ℕ) (E : Set ℝ) :=
  ((event f s n E).card:ℝ)/(sets n f).card

/-- Exponential form of the large deviation bounds, including events of probability zero. -/
theorem large_deviations {f : ℕ → ℕ} {s : ℝ}
    (hf : Tendsto (fun i : ℕ => ((f i:ℝ)-i)*(log i)^2/i) atTop (𝓝 s)) :
    (∀ E : Set ℝ, IsClosed E → ∀ v w : ℝ, 0 ≤ v → v < w →
      (∀ x ∈ E, 0 ≤ x → w ≤ rateFn x) →
      ∀ᶠ n in atTop, probability f s n E ≤ exp (-v*size (layer 1 n))) ∧
    (∀ G : Set ℝ, IsOpen G → ∀ x ∈ G, 0 ≤ x → ∀ v : ℝ, rateFn x < v →
      ∀ᶠ n in atTop, exp (-v*size (layer 1 n)) ≤ probability f s n G) := by
  constructor
  · intro E hE v w hv hw he
    obtain ⟨u,hu,hu'⟩ := exists_between hw
    filter_upwards [closed_upper hf hE (hv.trans hu.le) hu' he,
      speed.eventually (eventually_ge_atTop (log 2/(u-v)))] with n h hn
    have hlog := (div_le_iff₀ (sub_pos.mpr hu)).mp hn
    have h2 : 2*exp (-u*size (layer 1 n)) ≤ exp (-v*size (layer 1 n)) := by
      rw [← exp_log (by norm_num : (0:ℝ)<2),← exp_add,exp_le_exp]
      linarith
    rw [probability,div_le_iff₀ (Deletion.positive_count n f)]
    linarith only [h,mul_le_mul_of_nonneg_right h2 (Deletion.positive_count n f).le]
  intro G hG x hx hn v hv
  filter_upwards [open_lower hf hG hx hn hv] with n h
  rw [probability,le_div_iff₀ (Deletion.positive_count n f),mul_comm]
  exact h

end RulerInterval.Critical
#print axioms RulerInterval.Critical.compact_rate
#print axioms RulerInterval.Critical.speed
#print axioms RulerInterval.Critical.large_deviations
