import Probability.Markov.HorizonLaw
import Probability.Markov.ChainForecast
namespace RulerInterval
open Classical Filter Topology MeasureTheory Finset Marks Rounding
noncomputable section
variable {r : ℕ}

def scaled (K : ℕ) (f : (Fin r → ℝ) → ℝ) (w : Fin r → ℕ) :=
  f (fun j => (w j:ℝ)/K)

lemma cell_error {K : ℕ} (hk : 1 ≤ K) (i : Fin (K+1)) (y : ℝ)
    (hy : ((K:ℝ)+1)*y ∈ bin i) :
    y ∈ Set.Icc (0:ℝ) 1 ∧ ((i.val:ℝ)+1)/K ∈ Set.Icc (0:ℝ) 3 ∧
      |((i.val:ℝ)+1)/K-y| ≤ 3/(K:ℝ) := by
  have hp : 0 < (K:ℝ) := by positivity
  have hK : 1 ≤ (K:ℝ) := by exact_mod_cast hk
  have hi : (i.val:ℝ) ≤ K := Nat.cast_le.mpr (by omega)
  obtain ⟨h1,h2⟩ := hy
  have hy0 : 0 ≤ y := nonneg_of_mul_nonneg_right
    ((Nat.cast_nonneg _).trans h1.le) (by positivity)
  have hy1 : y ≤ 1 := by by_contra! hn; nlinarith
  refine ⟨⟨hy0,hy1⟩,⟨by positivity,?_⟩,?_⟩
  · rw [div_le_iff₀ hp]; linarith
  · rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,abs_le]
    constructor <;> linarith

lemma uniform_cell_error {r : ℕ} {f : (Fin r → ℝ) → ℝ} (hf : Continuous f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ w : Fin r → Fin (m+1), ∀ y, box w y →
    |f (fun j => (((w j).val:ℝ)+1)/(m:ℝ))-f y| < ε := by
  let B := Set.Icc (fun _ : Fin r => (0:ℝ)) (fun _ => (3:ℝ))
  have hu : UniformContinuousOn f B :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  have hl := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    (a := (3:ℝ))
  filter_upwards [hl.eventually (gt_mem_nhds hδ),eventually_ge_atTop 1] with m hm hk
  intro w y hy
  have h (j : Fin r) := cell_error hk _ _ (hy j)
  have h1 : (fun j => (((w j).val:ℝ)+1)/(m:ℝ)) ∈ B :=
    ⟨fun j => (h j).2.1.1,fun j => (h j).2.1.2⟩
  have h2 : y ∈ B := ⟨fun j => (h j).1.1,fun j => (h j).1.2.trans (by norm_num)⟩
  rw [← Real.dist_eq]
  refine hclose _ h1 _ h2 (lt_of_le_of_lt ?_ hm)
  exact (dist_pi_le_iff (by positivity : (0:ℝ) ≤ 3/(m:ℝ))).mpr
    (fun j => by rw [Real.dist_eq]; exact (h j).2.2)

lemma mean_limit {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ] (h : ChainLaw μ)
    {f : (Fin r → ℝ) → ℝ} (hf : Continuous f) (hb : ∀ y, |f y| ≤ 1) :
    Tendsto (fun m => roundedMean m (scaled m f)) atTop (𝓝 (∫ y, f y ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [uniform_cell_error hf (half_pos he)] with m hm
  let v := fun w : Fin r → Fin (m+1) => f (fun j => (((w j).val:ℝ)+1)/(m:ℝ))
  let g := fun w => (cell w).indicator (fun _ => v w)
  have hg (w) : Integrable (g w) μ := (integrable_const _).indicator (measurable_cell w)
  have hi : Integrable f μ := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have heq : roundedMean m (scaled m f) = ∫ y, ∑ w, g w y ∂μ := by
    unfold roundedMean scaled
    simp only [Nat.cast_add,Nat.cast_one]
    rw [integral_finset_sum _ (fun i _ => hg i)]
    exact sum_congr rfl fun w _ => by
      unfold g
      rw [integral_indicator (measurable_cell w),setIntegral_const,h.cells,smul_eq_mul]
  rw [heq,dist_eq_norm,← integral_sub (integrable_finset_sum _ (fun i _ => hg i)) hi]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C:=ε/2) ?_) (by simp; linarith)
  filter_upwards [h.support] with y hy
  obtain ⟨w,hw,hu⟩ := one_cell (m) y hy
  rw [sum_eq_single w]
  · simpa [g,hw,Real.norm_eq_abs,v] using (hm w y hw).le
  · intro u _ hn
    simp [g,show y ∉ cell u from fun h => hn (hu _ h)]
  · simp


end
end RulerInterval
#print axioms RulerInterval.mean_limit
