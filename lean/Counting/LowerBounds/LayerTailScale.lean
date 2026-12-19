import Counting.LowerBounds.LayerReturn

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

lemma slack_limit : Tendsto slack atTop (𝓝 0) := by
  unfold slack
  simpa [slack,Pi.inv_def] using log_limit.inv_tendsto_atTop.pow 3

lemma tail_scale {p : ℝ} (hp : 0 < p) :
    ∀ᶠ K : ℕ in atTop, 0 < slack K ∧ slack K ≤ 1/6 ∧
      384*log K ≤ slack K^2*(p*cutoff K) ∧ 1 ≤ slack K*(p*cutoff K) := by
  filter_upwards [positive,slack_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6)),
    (unit_limit 9).eventually (eventually_ge_atTop (768/p)),
    cutoff_limit.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    log_limit.eventually (eventually_ge_atTop 1)] with K hk he hx hl hh
  obtain ⟨hk,hy⟩ := hk
  have hpos : 0 < slack K := by unfold slack; positivity
  have hL := (lt_div_iff₀ (show 0 < unit 2 K by unfold unit; positivity)).mp hl
  have ht : 384*log K ≤ slack K^2*(p*cutoff K) := by
    unfold slack
    have h1 := (div_le_div_iff₀ hp (pow_pos hy 9)).mp hx
    unfold unit at hL
    field_simp at hL ⊢
    rw [div_lt_iff₀ (by positivity)] at hL
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (pow_pos hy 2)
    linarith [mul_lt_mul_of_pos_right hL hp]
  refine ⟨hpos,he.le,ht,?_⟩
  have hu : slack K^2 ≤ slack K := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ p*cutoff K by positivity)]

lemma tail_upper {K U : ℕ} (hk : 2 ≤ K) (hu : U ≤ 2*K) (hv : K ≤ U) :
    log U ≤ 2*log K ∧ ((K:ℝ)+1)^3/3 ≤ (U:ℝ)^4 := by
  have hx : (2:ℝ) ≤ K := by exact_mod_cast hk
  have hy : (K:ℝ) ≤ U := by exact_mod_cast hv
  have hz : (U:ℝ) ≤ 2*K := by exact_mod_cast hu
  constructor
  · rw [← show ((2:ℕ):ℝ) = 2 by norm_num,← log_pow]
    exact log_le_log (by linarith) (by nlinarith)
  · have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (K:ℝ)+1)
      (show (K:ℝ)+1 ≤ 3/2*U by linarith) 3
    linarith [mul_le_mul_of_nonneg_right (hx.trans hy) (show 0 ≤ (U:ℝ)^3 by positivity),
      show 0 ≤ (U:ℝ)^3 by positivity]

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.tail_scale
#print axioms RulerInterval.Layers.Scale.tail_upper
