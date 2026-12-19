import Probability.Markov.SeedStep

noncomputable section
open Classical MeasureTheory Set
namespace Marks

lemma row_integral (f : ℝ → ℝ) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) :
    (∫ y, if 1 < a+y then f y else 0 ∂unitLaw) =
      ∫ y in Ioc (1-a) 1, f y := by
  have he : Ioc (0:ℝ) 1 ∩ Ioi (1-a) = Ioc (1-a) 1 := by
    ext y
    simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
    have := ha.2
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    · exact fun h => ⟨⟨by linarith [h.1],h.2⟩,h.1⟩
  rw [← he,← setIntegral_indicator measurableSet_Ioi]
  unfold unitLaw
  refine setIntegral_congr_fun measurableSet_Ioc (fun y _ => ?_)
  simp only [indicator,mem_Ioi,sub_lt_iff_lt_add',add_comm a y]

def advance (z : ℝ × ℝ) := nextState z.1 z.2

lemma advance_meas : Measurable advance := by unfold advance nextState; fun_prop

theorem stationary : (initial.prod unitLaw).map advance = initial := by
  haveI : IsProbabilityMeasure ((initial.prod unitLaw).map advance) :=
    isProbabilityMeasure_map advance_meas.aemeasurable
  ext S hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((initial.prod unitLaw).map advance).real S = initial.real S
  rw [← integral_indicator_one hs,← integral_indicator_one hs]
  let f := S.indicator (1 : ℝ → ℝ)
  have hf : Measurable f := measurable_one.indicator hs
  have hb (y) : ‖f y‖ ≤ 1 := by by_cases h : y ∈ S <;> simp [f,h]
  have hi : Integrable (fun z => f (advance z)) (initial.prod unitLaw) :=
    (integrable_const (1:ℝ)).mono' (hf.comp advance_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hb _)
  let g := fun a y : ℝ => if 1 < a+y then 2*f y else 0
  have hg : Integrable (Function.uncurry g) (unitLaw.prod unitLaw) := by
    have hm : Measurable (Function.uncurry g) :=
      Measurable.ite (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
        (measurable_const.mul (hf.comp measurable_snd)) measurable_const
    refine (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry,g]
    split
    · rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith [hb z.2]
    · norm_num
  change (∫ y, f y ∂(initial.prod unitLaw).map advance) = ∫ y, f y ∂initial
  rw [integral_map advance_meas.aemeasurable hf.aestronglyMeasurable,
    integral_prod _ hi,initial_integral,initial_integral]
  refine Eq.trans ?_ ((integral_integral_swap (f:=g) hg).trans ?_)
  · refine setIntegral_congr_fun measurableSet_Ioc (fun a ha => ?_)
    have hh := rescale f (by norm_num : (0:ℝ)<1) ha.1
    simp only [one_mul] at hh
    change 2*a*(∫ u, f (nextState a u) ∂unitLaw) = ∫ y, g a y ∂unitLaw
    unfold g
    rw [row_integral (fun y => 2*f y) ha,integral_const_mul,unitLaw,hh]
    have hp := ha.1
    field_simp
    ring
  · refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
    change (∫ a, g a y ∂unitLaw) = 2*y*f y
    unfold g
    simp_rw [add_comm _ y]
    rw [row_integral (fun _ => 2*f y) hy,setIntegral_const,Real.volume_real_Ioc,
      sub_sub_cancel,max_eq_left hy.1.le,smul_eq_mul]
    ring

#print axioms stationary
end Marks
