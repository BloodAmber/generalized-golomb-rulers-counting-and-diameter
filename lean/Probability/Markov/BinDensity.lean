import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory Set
namespace Rounding
variable {K : ℕ}

def bin (i : Fin (K+1)) : Set ℝ := Ioc (i.val:ℝ) (i.val+1)

def part (i : Fin (K+1)) (f : ℝ → ℝ) := (bin i).indicator (fun y => f y / y)

def density (K : ℕ) : (r : ℕ) → (Fin r → Fin (K+1)) → ℝ → ℝ
  | 0, _, x => max x 0
  | r+1, w, x => ∫ y in Ioc ((K:ℝ)+1-x) (K+1),
      part (w 0) (density K r (Fin.tail w)) y

structure Regular (f : ℝ → ℝ) : Prop where
  mono : Monotone f
  bounds : ∀ x, 0 ≤ f x ∧ f x ≤ max x 0

lemma part_bounds {f : ℝ → ℝ} (h : Regular f) (i : Fin (K+1)) (y : ℝ) :
    0 ≤ part i f y ∧ part i f y ≤ 1 := by
  by_cases hy : y ∈ bin i
  · have h0 : 0 < y := lt_of_le_of_lt (Nat.cast_nonneg _) hy.1
    rw [part,indicator_of_mem hy]
    exact ⟨div_nonneg (h.bounds y).1 h0.le,(div_le_one h0).mpr
      ((h.bounds y).2.trans_eq (max_eq_left h0.le))⟩
  · simp [part,hy]

lemma part_int {f : ℝ → ℝ} (h : Regular f) (i : Fin (K+1)) (a b : ℝ) :
    IntegrableOn (part i f) (Ioc a b) := by
  have hm : Measurable (part i f) :=
    (h.mono.measurable.div measurable_id).indicator measurableSet_Ioc
  refine ((integrableOn_const (C := (1:ℝ))).mpr (Or.inr measure_Ioc_lt_top)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (part_bounds h i y).1]
  exact (part_bounds h i y).2

lemma regular (K r : ℕ) (w : Fin r → Fin (K+1)) : Regular (density K r w) := by
  induction r with
  | zero => exact ⟨fun _ _ h => max_le_max h le_rfl,fun x => ⟨le_max_right _ _,le_rfl⟩⟩
  | succ n ih =>
    have h := ih (Fin.tail w)
    constructor
    · intro x z hx
      rw [density,density]
      refine setIntegral_mono_set (part_int h _ _ _)
        (Filter.Eventually.of_forall (fun y => (part_bounds h _ y).1)) ?_
      exact Filter.Eventually.of_forall (fun y hy => ⟨by linarith [hy.1],hy.2⟩)
    · intro x
      rw [density]
      refine ⟨setIntegral_nonneg measurableSet_Ioc (fun y _ => (part_bounds h _ y).1),?_⟩
      refine (setIntegral_mono_on (part_int h _ _ _)
        ((integrableOn_const (C := (1:ℝ))).mpr (Or.inr measure_Ioc_lt_top)) measurableSet_Ioc
        (fun y _ => (part_bounds h _ y).2)).trans ?_
      rw [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,mul_one]
      simp

#print axioms regular
end Rounding
