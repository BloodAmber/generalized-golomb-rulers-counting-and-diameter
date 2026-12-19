import Probability.Windows.GapScale
import Probability.Windows.Exponential

noncomputable section
open Classical Filter Topology MeasureTheory LMScale Rounding Finset
namespace Marks
variable {r K : ℕ}

def cell (w : Fin r → Fin (K+1)) := {y | box w y}

lemma measurable_cell (w : Fin r → Fin (K+1)) : MeasurableSet (cell w) := by
  unfold cell box
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun j => measurableSet_Ioc.preimage
    (measurable_const.mul (measurable_pi_apply j))

structure ChainLaw (μ : Measure (Fin r → ℝ)) : Prop where
  support : ∀ᵐ y ∂μ, ∀ j, y j ∈ Set.Ioc (0:ℝ) 1
  cells : ∀ K, ∀ w : Fin r → Fin (K+1), μ.real (cell w) = target K r w

lemma one_cell (K : ℕ) (y : Fin r → ℝ) (hy : ∀ j, y j ∈ Set.Ioc (0:ℝ) 1) :
    ∃! w : Fin r → Fin (K+1), y ∈ cell w := by
  have h (j : Fin r) : ((K:ℝ)+1)*y j ∈ Set.Ioc (0:ℝ) (K+1) :=
    ⟨mul_pos (by positivity) (hy j).1,mul_le_of_le_one_right (by positivity) (hy j).2⟩
  let w := fun j => (bin_unique (K:=K) (h j)).exists.choose
  have hw : y ∈ cell w := fun j => (bin_unique (K:=K) (h j)).exists.choose_spec
  exact ⟨w,hw,fun u hu => funext fun j => (bin_unique (K:=K) (h j)).unique (hu j) (hw j)⟩

def avgTest (m K : ℕ) (f : (Fin r → ℝ) → ℝ) : Test m r (Fin (K+1)) :=
  fun z => f (fun j => scaledGap m (z.2 j))

lemma forecast_sum (m K : ℕ) (f : (Fin r → ℝ) → ℝ) :
    forecast (avgTest m K f) = ∑ w, target K r w * f (fun j => scaledGap m (w j)) := by
  unfold forecast
  rw [Fintype.sum_prod_type]
  simp only [RulerMixing.indepRandWindow,avgTest,mul_assoc,← mul_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h : (0:ℝ) < ((m-r+1:ℕ):ℝ) := by positivity
  rw [← mul_assoc,one_div,inv_mul_cancel₀ h.ne',one_mul]

lemma forecast_limit {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ] (h : ChainLaw μ)
    {f : (Fin r → ℝ) → ℝ} (hf : Continuous f) (hb : ∀ y, |f y| ≤ 1) :
    Tendsto (fun m => forecast (avgTest m (index m) f)) atTop (𝓝 (∫ y, f y ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [uniform_gap_error hf (half_pos he)] with m hm
  let v := fun w : Fin r → Fin (index m+1) => f (fun j => scaledGap m (w j))
  let g := fun w => (cell w).indicator (fun _ => v w)
  have hg (w) : Integrable (g w) μ := (integrable_const _).indicator (measurable_cell w)
  have hi : Integrable f μ := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have heq : forecast (avgTest m (index m) f) = ∫ y, ∑ w, g w y ∂μ := by
    rw [forecast_sum,integral_finset_sum _ (fun i _ => hg i)]
    exact sum_congr rfl fun w _ => by
      unfold g
      rw [integral_indicator (measurable_cell w),setIntegral_const,h.cells,smul_eq_mul]
  rw [heq,dist_eq_norm,← integral_sub (integrable_finset_sum _ (fun i _ => hg i)) hi]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C:=ε/2) ?_) (by simp; linarith)
  filter_upwards [h.support] with y hy
  obtain ⟨w,hw,hu⟩ := one_cell (index m) y hy
  rw [sum_eq_single w]
  · simpa [g,hw,Real.norm_eq_abs,v] using (hm w y hw).le
  · intro u _ hn
    simp [g,show y ∉ cell u from fun h => hn (hu _ h)]
  · simp

#print axioms forecast_limit

theorem fixed_test_tail {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]
    (h : ChainLaw μ) (hr : 1 ≤ r)
    {f : (Fin r → ℝ) → ℝ} (hf : Continuous f) (hb : ∀ y, |f y| ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∃ hrm : r ≤ m,
      ∀ pick : Rule, (∀ A ∈ rulers m, pick A ∈ A) →
      let S := sample m pick
      ((S.filter (fun x => ε < |empirical hrm (avgTest m (index m) f) x -
        ∫ y, f y ∂μ|)).card:ℝ) ≤ 2*(S.card*Real.exp (-(c*m))) := by
  obtain ⟨c,hc,hc'⟩ := exponential_windows (half_pos he)
  have hconst : Tendsto (fun m : ℕ => (r:ℝ)/(m:ℝ)^((3:ℝ)/40)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop
      (by norm_num : (0:ℝ)<3/40)).comp tendsto_natCast_atTop_atTop)
  have h1 := hc' (fun _ => r) (Eventually.of_forall (fun _ => hr)) hconst
  have h2 := Metric.tendsto_nhds.mp (forecast_limit h hf hb) _ (half_pos he)
  refine ⟨c/r,by positivity,?_⟩
  filter_upwards [h1,h2] with m hm hh
  obtain ⟨hrm,hsub⟩ := hm
  refine ⟨hrm,?_⟩
  intro pick hp
  have hw := hsub pick hp (avgTest m (index m) f) (fun _ => hb _)
  rw [show c/r*(m:ℝ) = c*m/r by ring]
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hw
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,?_⟩
  rw [Real.dist_eq] at hh
  have ht := abs_sub_le (empirical hrm (avgTest m (index m) f) x)
    (forecast (avgTest m (index m) f)) (∫ y, f y ∂μ)
  linarith

#print axioms fixed_test_tail
end Marks
