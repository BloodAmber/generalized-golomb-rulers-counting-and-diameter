import Counting.Interval.SoftRows

noncomputable section
namespace RulerInterval.Soft
open Finset Real
variable {a : ℝ} {n x y : ℕ}

open Greedy

def potential (a : ℝ) (x : ℕ) := log (1+(x:ℝ)*exp (-(4*a*x)))

lemma surcharge (ha : 0 < a) (hx : x ∈ Icc 1 (2*n)) :
    (lmCap x:ℝ)*price a n x ≤ (x:ℝ)*potential a x + exp (-(a*x))/a := by
  have hcap : (lmCap x:ℝ) ≤ x := Nat.cast_le.mpr (Nat.sub_le x 1)
  apply (mul_le_mul_of_nonneg_right hcap (price_nn ha n x)).trans
  let z := exp (-(4*a*x))
  let d := exp (-(a*x))/a
  have hz : 0 < z := exp_pos _
  have hd : 0 < d := by unfold d; positivity
  have he : 1+odds a x = 1+(x+d)*z := rfl
  rw [price,if_pos hx,he]
  change (x:ℝ)*log (1+(x+d)*z) ≤ x*log (1+x*z)+d
  have ht := log_le_sub_one_of_pos (by positivity : 0 < (1+(x+d)*z)/(1+x*z))
  rw [log_div (by positivity) (by positivity)] at ht
  have hu := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) x)
  have hb : (x:ℝ)*((1+(x+d)*z)/(1+x*z)-1) ≤ d := by
    rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith
  linarith

def freeEnergy (a : ℝ) (n : ℕ) :=
  4*a*n + ∑ x ∈ Icc 1 (2*n), (x:ℝ)*potential a x

theorem upper (ha : 0 < a) (n : ℕ) :
    log (sets n lmCap).card ≤ freeEnergy a n + 1/a^2 + 3*log ((n:ℝ)+1) := by
  let C := cost (4*a) (price a n) (2*n) n lmCap
  have hc : 0 ≤ C := add_nonneg (by positivity)
    (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (price_nn ha n i))
  have h1 := sum_le_sum (s:=Icc 1 (2*n)) (fun _ hx => surcharge ha hx)
  rw [sum_add_distrib,← sum_div] at h1
  have h2 := forward_series ha 0 (2*n)
  simp only [Nat.cast_zero,mul_zero,neg_zero,exp_zero] at h2
  have h3 : C ≤ freeEnergy a n + 1/a^2 := by
    have h4 := div_le_div_of_nonneg_right h2 ha.le
    have hh : 1/a/a = 1/a^2 := by field_simp; ring
    rw [hh] at h4
    unfold C cost freeEnergy
    linarith
  have he : ∅ ∈ sets n lmCap := by
    classical
    simp [sets,Marks.sorted,Marks.differences]
  have hpos : 0 < ((sets n lmCap).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,he⟩)
  have h := (certificate ha n).all_lengths lmCap
  rw [height,if_neg (by simp only [mem_Icc]; omega)] at h
  have h4 : ((sets n lmCap).card:ℝ) ≤ ((n:ℝ)+1)^3 * exp C := by
    change _ ≤ 1 + (n:ℝ)*(n+1)*((n+1)*exp C) at h
    linarith [one_le_exp hc,show 0 ≤ (n:ℝ)*exp C by positivity,
      show 0 ≤ (n:ℝ)^2*exp C by positivity]
  have h5 := log_le_log hpos h4
  rw [log_mul (by positivity) (by positivity),log_pow,log_exp] at h5
  push_cast at h5
  linarith

end RulerInterval.Soft
#print axioms RulerInterval.Soft.upper
