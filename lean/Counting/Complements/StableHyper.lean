import Counting.Complements.RunRank
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Derivative
namespace ComplementPairs.Stage.Stable
open Polynomial
noncomputable section
def H (a b k : ℕ) (z : ℂ) := ((1+X)^a * (1+C z*X)^b).coeff k
def det (x y : ℂ) := x.re*y.im - x.im*y.re
variable (a b k : ℕ) (z : ℂ)

lemma real_H (r : ℝ) : H a b k r = (hyper a b k r : ℂ) := by
  unfold H hyper
  conv_rhs => rw [← Complex.ofRealHom_eq_coe,← coeff_map]
  simp

@[simp] lemma base : H a b 0 z = 1 := by unfold H; rw [← constantCoeff_apply]; simp only [map_mul,map_pow,map_add,map_one,show constantCoeff (X : ℂ[X]) = 0 by simp,mul_zero,add_zero,one_pow,one_mul]

lemma left : H (a+1) b (k+1) z = H a b (k+1) z + H a b k z := by
  unfold H
  rw [pow_succ, mul_right_comm, mul_add,mul_one,coeff_add,coeff_mul_X]

lemma right : H a (b+1) (k+1) z = H a b (k+1) z + z*H a b k z := by
  unfold H
  rw [pow_succ,← mul_assoc,mul_add,mul_one,coeff_add,mul_comm _ (C z * X),
    mul_right_comm (C z),coeff_mul_X,coeff_C_mul]

lemma step :
    H a b (k+1) z * (k+1 : ℂ) =
      (a:ℂ)*H (a-1) b k z + (b:ℂ)*(z*H a (b-1) k z) := by
  unfold H
  rw [← coeff_derivative,derivative_mul,derivative_pow,derivative_pow]
  simp only [derivative_add,derivative_one,derivative_X,derivative_mul,derivative_C,
    zero_mul,zero_add,mul_one]
  rw [mul_assoc (C (a:ℂ)),show (1+X)^a * (C (b:ℂ) * (1+C z*X)^(b-1) * C z) =
      C (b:ℂ) * (C z * ((1+X)^a * (1+C z*X)^(b-1))) by ring]
  simp [coeff_add,coeff_C_mul]

lemma det_mul (x y w : ℂ) : det (w*x) (w*y) = Complex.normSq w * det x y := by
  simp [det,Complex.normSq_apply]; ring

lemma det_symm (x y : ℂ) : det y x = -det x y := by unfold det; ring

lemma split_det (x y u v : ℂ) (a b k : ℕ)
    (h : y * (k+1:ℂ) = (a:ℂ)*u + (b:ℂ)*v) :
    ((k:ℝ)+1)*det x y = a*det x u + b*det x v ∧
    ((k:ℝ)+1)*det y (z*x) = a*det u (z*x) + b*det v (z*x) := by
  have h1 := congrArg (det x) h
  have h2 := congrArg (fun w => det w (z*x)) h
  simp [det] at h1 h2 ⊢
  constructor
  · linear_combination h1
  · linear_combination h2

def good (z x y : ℂ) := 0 ≤ det x y ∧ 0 ≤ det y (z*x)

lemma pos_det {z x : ℂ} (hz : 0 < z.im) (hx : x ≠ 0) : 0 < det x (z*x) := by
  rw [show det x (z*x) = Complex.normSq x * z.im by simp [det,Complex.normSq_apply]; ring]
  exact mul_pos (Complex.normSq_pos.mpr hx) hz

lemma from_left {z x y : ℂ} (hz : 0 < z.im) (h : good z x y) (hy : y ≠ 0) :
    0 ≤ det (y+x) y ∧ 0 < det y (z*(y+x)) := by
  obtain ⟨h1,h2⟩ := h
  have hp := pos_det hz hy
  rw [show det (y+x) y = det x y by unfold det; simp; ring,
    show det y (z*(y+x)) = det y (z*y) + det y (z*x) by unfold det; simp; ring]
  exact ⟨h1,add_pos_of_pos_of_nonneg hp h2⟩

lemma from_right {z x y : ℂ} (hz : 0 < z.im) (h : good z x y) (hy : y ≠ 0) :
    0 < det (y+z*x) (z*y) ∧ 0 ≤ det (z*y) (z*(y+z*x)) := by
  obtain ⟨h1,h2⟩ := h
  have hp := pos_det hz hy
  rw [show det (y+z*x) (z*y) = det y (z*y) + det (z*x) (z*y) by simp [det]; ring,
    det_mul,det_mul,show det y (y+z*x) = det y (z*x) by simp [det]; ring]
  exact ⟨add_pos_of_pos_of_nonneg hp (mul_nonneg (Complex.normSq_nonneg _) h1),
    mul_nonneg (Complex.normSq_nonneg _) h2⟩

theorem sector {z : ℂ} (hz : 0 < z.im) (hk : k < a+b) :
    let x := H a b k z
    let y := H a b (k+1) z
    good z x y ∧ y ≠ 0 ∧ (0 < a → 0 < det y (z*x)) ∧ (0 < b → 0 < det x y) := by
  dsimp only
  induction k generalizing a b with
  | zero =>
    have hs := step a b 0 z
    simp only [base,Nat.cast_zero,zero_add,mul_one] at hs
    rw [hs,base]
    have h1 : det 1 ((a:ℂ)+(b:ℂ)*z) = b*z.im := by simp [det]
    have h2 : det ((a:ℂ)+(b:ℂ)*z) (z*1) = a*z.im := by simp [det]; ring
    have h3 : 0 < a → 0 < det ((a:ℂ)+(b:ℂ)*z) (z*1) := by
      rw [h2]; intro ha; positivity
    have h4 : 0 < b → 0 < det 1 ((a:ℂ)+(b:ℂ)*z) := by
      rw [h1]; intro hb; positivity
    refine ⟨by unfold good; rw [h1,h2]; constructor <;> positivity,?_,h3,h4⟩
    intro e
    rcases (show 0 < a ∨ 0 < b by omega) with ha|hb
    · specialize h3 ha; simp [e,det] at h3
    · specialize h4 hb; simp [e,det] at h4
  | succ k ih =>
    let x := H a b (k+1) z
    let y := H a b (k+1+1) z
    let u := H (a-1) b (k+1) z
    let v := z * H a (b-1) (k+1) z
    have hl (ha : 0 < a) : 0 ≤ det x u ∧ 0 < det u (z*x) := by
      obtain ⟨hg,hn,_⟩ := ih (a-1) b (by omega)
      have he : x = u + H (a-1) b k z := by
        simpa only [Nat.sub_add_cancel ha] using left (a-1) b k z
      rw [he]
      exact from_left hz hg hn
    have hr (hb : 0 < b) : 0 < det x v ∧ 0 ≤ det v (z*x) := by
      obtain ⟨hg,hn,_⟩ := ih a (b-1) (by omega)
      have he : x = H a (b-1) (k+1) z + z*H a (b-1) k z := by
        simpa only [Nat.sub_add_cancel hb] using right a (b-1) k z
      rw [he]
      exact from_right hz hg hn
    obtain ⟨h1,h2⟩ := split_det z x y u v a b (k+1) (step a b (k+1) z)
    have hp : 0 < ((↑(k+1 : ℕ):ℝ)+1) := by positivity
    have ha1 : 0 ≤ a*det x u ∧ 0 ≤ a*det u (z*x) := by
      by_cases ha : 0 < a
      · exact ⟨mul_nonneg (by positivity) (hl ha).1,mul_nonneg (by positivity) (hl ha).2.le⟩
      simp [show a = 0 by omega]
    have hb1 : 0 ≤ b*det x v ∧ 0 ≤ b*det v (z*x) := by
      by_cases hb : 0 < b
      · exact ⟨mul_nonneg (by positivity) (hr hb).1.le,mul_nonneg (by positivity) (hr hb).2⟩
      simp [show b = 0 by omega]
    have l (ha : 0 < a) : 0 < det y (z*x) := by
      apply pos_of_mul_pos_right _ hp.le
      rw [h2]
      exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (hl ha).2) hb1.2
    have r (hb : 0 < b) : 0 < det x y := by
      apply pos_of_mul_pos_right _ hp.le
      rw [h1]
      exact add_pos_of_nonneg_of_pos ha1.1 (mul_pos (by positivity) (hr hb).1)
    refine ⟨⟨nonneg_of_mul_nonneg_right (h1.symm ▸ add_nonneg ha1.1 hb1.1) hp,
      nonneg_of_mul_nonneg_right (h2.symm ▸ add_nonneg ha1.2 hb1.2) hp⟩,?_,l,r⟩
    change y ≠ 0
    intro e
    rcases (show 0 < a ∨ 0 < b by omega) with ha|hb
    · specialize l ha; simp [e,det] at l
    · specialize r hb; simp [e,det] at r

end
end ComplementPairs.Stage.Stable
#print axioms ComplementPairs.Stage.Stable.sector
