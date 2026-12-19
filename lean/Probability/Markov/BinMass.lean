import Probability.Markov.BinDensity
import Probability.Markov.BoundaryMass

noncomputable section
open MeasureTheory Set
namespace Rounding
variable {K : ℕ}

lemma bin_unique {y : ℝ} (hy : y ∈ Ioc (0:ℝ) (K+1)) : ∃! i : Fin (K+1), y ∈ bin i := by
  have hp : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr hy.1
  have hk : ⌈y⌉₊ ≤ K+1 := Nat.ceil_le.mpr (by simpa using hy.2)
  let i : Fin (K+1) := ⟨⌈y⌉₊-1,by omega⟩
  have he : i.val+1 = ⌈y⌉₊ := by simp [i,Nat.sub_add_cancel hp]
  have h1 : y ≤ (i.val:ℝ)+1 := by
    simpa only [← he,Nat.cast_add,Nat.cast_one] using Nat.le_ceil y
  have h2 : (i.val:ℝ) < y := by
    by_contra! h
    have := Nat.ceil_le.mpr h
    omega
  refine ⟨i,⟨h2,h1⟩,fun j hj => Fin.ext ?_⟩
  have h3 : j.val < i.val+1 := by exact_mod_cast hj.1.trans_le h1
  have h4 : i.val < j.val+1 := by exact_mod_cast h2.trans_le hj.2
  omega

lemma sum_density (K r : ℕ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (K+1)) :
    ∑ w, density K r w x = x := by
  induction r generalizing x with
  | zero => simp [density,max_eq_left hx.1.le]
  | succ n ih =>
    rw [split_words]
    simp only [density,Fin.cons_zero,Fin.tail_cons]
    have hsum (i : Fin (K+1)) :
        (∑ w, ∫ y in Ioc ((K:ℝ)+1-x) (K+1), part i (density K n w) y) =
        ∫ y in Ioc ((K:ℝ)+1-x) (K+1), ∑ w, part i (density K n w) y :=
      (integral_finset_sum _ (fun w _ => part_int (regular K n w) i _ _)).symm
    simp_rw [hsum]
    rw [← integral_finset_sum _ (fun i _ =>
      integrable_finset_sum _ (fun w _ => part_int (regular K n w) i _ _))]
    have hconst : (∫ _ in Ioc ((K:ℝ)+1-x) (K+1), (1:ℝ)) = x := by
      simp [setIntegral_const,Real.volume_real_Ioc,max_eq_left hx.1.le]
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc ?_) hconst
    intro y hy
    have hy' : y ∈ Ioc (0:ℝ) (K+1) := ⟨by linarith [hx.2,hy.1],hy.2⟩
    obtain ⟨i,hi,hu⟩ := bin_unique hy'
    dsimp only
    rw [Finset.sum_eq_single i]
    · simp only [part,indicator_of_mem hi,← Finset.sum_div,ih hy',div_self hy'.1.ne']
    · intro j _ hj
      simp [part,show y ∉ bin j from fun h => hj (hu _ h)]
    · simp

#print axioms sum_density

lemma linear_mass {b : ℝ} (hb : 0 ≤ b) :
    (∫ x in Ioc 0 b, x) = b^2/2 := by
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=b) (fun x : ℝ => x) b
  simp only [sub_self,sub_zero] at h
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),intervalIntegral.integral_const] at h
  rw [← intervalIntegral.integral_of_le hb]
  simp only [sub_zero,smul_eq_mul] at h
  linarith

def first (i : Fin (K+1)) (f : ℝ → ℝ) := (bin i).indicator f

lemma first_int (i : Fin (K+1)) {f : ℝ → ℝ} (h : Regular f) :
    IntegrableOn (first i f) (Ioc 0 ((K:ℝ)+1)) := by
  have hm : Measurable (first i f) := h.mono.measurable.indicator measurableSet_Ioc
  refine ((integrableOn_const (C := (K:ℝ)+1)).mpr (Or.inr measure_Ioc_lt_top)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ bin i
  · rw [first,indicator_of_mem hy,Real.norm_eq_abs,abs_of_nonneg (h.bounds y).1]
    refine (h.bounds y).2.trans (max_le ?_ (by positivity))
    have hi : (i.val:ℝ) ≤ K := Nat.cast_le.mpr (by omega)
    linarith [hy.2]
  · simp [first,hy]; positivity

#print axioms linear_mass

def rounded (K n : ℕ) (w : Fin (n+1) → Fin (K+1)) : ℝ :=
  (2 / ((K:ℝ)+1)^2) * ∫ x in Ioc 0 ((K:ℝ)+1),
    first (w 0) (density K n (Fin.tail w)) x

lemma rounded_prob (K n : ℕ) : RulerWindowTV.IsProb (rounded K n) where
  nonneg w := by
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun x _ => ?_)
    exact indicator_nonneg (fun y _ => ((regular K n (Fin.tail w)).bounds y).1) x
  sum_eq_one := by
    unfold rounded
    rw [← Finset.mul_sum,← integral_finset_sum (Finset.univ : Finset (Fin (n+1) → Fin (K+1))) (fun w _ =>
      first_int (w 0) (regular K n (Fin.tail w)))]
    have hs : (∫ x in Ioc 0 ((K:ℝ)+1),
        ∑ w : Fin (n+1) → Fin (K+1), first (w 0) (density K n (Fin.tail w)) x) =
        ∫ x in Ioc 0 ((K:ℝ)+1), x := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      obtain ⟨i,hi,hu⟩ := bin_unique hx
      dsimp only
      rw [split_words,Finset.sum_eq_single i]
      · simp only [Fin.cons_zero,Fin.tail_cons,first,indicator_of_mem hi,sum_density K n hx]
      · intro j _ hj
        simp [first,show x ∉ bin j from fun h => hj (hu _ h)]
      · simp
    rw [hs,linear_mass (by positivity)]
    field_simp

#print axioms rounded_prob
end Rounding
