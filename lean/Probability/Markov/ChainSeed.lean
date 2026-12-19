import Probability.Markov.ChainForecast
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open Classical MeasureTheory Set Rounding
namespace Marks

def unitLaw : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitLaw where
  measure_univ := by simp [unitLaw,Real.volume_Ioc]

def initial : Measure ℝ := unitLaw.withDensity (fun x => ENNReal.ofReal (2*x))

lemma initial_integral (f : ℝ → ℝ) :
    ∫ y, f y ∂initial = ∫ y in Ioc (0:ℝ) 1, 2*y*f y := by
  unfold initial unitLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
  have hp : 0 < y := hy.1
  simp [ENNReal.toReal_ofReal (show 0 ≤ 2*y by positivity)]

instance : IsProbabilityMeasure initial where
  measure_univ := by
    have h := initial_integral (fun _ => 1)
    simp only [integral_const,smul_eq_mul,mul_one] at h
    rw [integral_const_mul,linear_mass (by norm_num)] at h
    have he : initial.real univ = 1 := by linarith
    change (initial univ).toReal = 1 at he
    have hn : initial univ ≠ ⊤ := by intro ht; simp [ht] at he
    rw [← ENNReal.ofReal_toReal hn,he,ENNReal.ofReal_one]

def combine (n : ℕ) (z : ℝ × (Fin n → ℝ)) : Fin (n+1) → ℝ := Fin.cons z.1 z.2

lemma measurable_combine (n : ℕ) : Measurable (combine n) := by
  refine measurable_pi_lambda _ fun i => ?_
  cases i using Fin.cases with
  | zero => simpa [combine] using (measurable_fst : Measurable (fun z : ℝ × (Fin n → ℝ) => z.1))
  | succ i =>
    simp only [combine,Fin.cons_succ]
    exact (measurable_pi_apply i).comp measurable_snd

def seeds : (n : ℕ) → Measure (Fin n → ℝ)
  | 0 => Measure.dirac 0
  | n+1 => (unitLaw.prod (seeds n)).map (combine n)

instance seeds_prob (n : ℕ) : IsProbabilityMeasure (seeds n) := by
  induction n with
  | zero => rw [seeds]; infer_instance
  | succ n ih =>
    rw [seeds]
    exact isProbabilityMeasure_map (measurable_combine n).aemeasurable

def nextState (a u : ℝ) := 1-a+a*u

def trajectory : (n : ℕ) → ℝ → (Fin n → ℝ) → Fin n → ℝ
  | 0, _, _ => 0
  | n+1, a, u =>
    let y := nextState a (u 0)
    Fin.cons y (trajectory n y (Fin.tail u))

lemma trajectory_meas (n : ℕ) :
    Measurable (fun z : ℝ × (Fin n → ℝ) => trajectory n z.1 z.2) := by
  induction n with
  | zero => simp [trajectory]
  | succ n ih =>
    let y := fun z : ℝ × (Fin (n+1) → ℝ) => nextState z.1 (z.2 0)
    have hy : Measurable y := by unfold y nextState; fun_prop
    have ht : Measurable (fun z : ℝ × (Fin (n+1) → ℝ) => Fin.tail z.2) :=
      measurable_pi_lambda _ (fun i => (measurable_pi_apply i.succ).comp measurable_snd)
    exact (measurable_combine n).comp (hy.prodMk (ih.comp (hy.prodMk ht)))

#print axioms initial_integral
#print axioms trajectory_meas

def path (n : ℕ) (z : ℝ × (Fin n → ℝ)) := combine n (z.1, trajectory n z.1 z.2)

lemma path_meas (n : ℕ) : Measurable (path n) :=
  (measurable_combine n).comp (measurable_fst.prodMk (trajectory_meas n))

def chain (n : ℕ) := (initial.prod (seeds n)).map (path n)

instance chain_prob (n : ℕ) : IsProbabilityMeasure (chain n) :=
  isProbabilityMeasure_map (path_meas n).aemeasurable

lemma state_range {a u : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (hu : u ∈ Ioc (0:ℝ) 1) :
    nextState a u ∈ Ioc (0:ℝ) 1 := by
  unfold nextState
  exact ⟨add_pos_of_nonneg_of_pos (sub_nonneg.mpr ha.2) (mul_pos ha.1 hu.1),
    by linarith [mul_le_of_le_one_right ha.1.le hu.2]⟩

#print axioms chain_prob
end Marks
