import Diameter.Sublinear.SublinearStrip

noncomputable section
namespace Sublinear
open Finset

def density (K : ℕ) (δ lam : ℝ) (i j : ℕ) :=
  raw K δ i j + lam * change K i j

variable {K i j : ℕ} {δ lam : ℝ}

theorem density_rows (δ lam : ℝ) (hi : i ∈ Icc 1 K) :
    ∑ j ∈ Icc 1 K, density K δ lam i j = target K δ i := by
  simp only [density,sum_add_distrib,← mul_sum,change_sum,mul_zero,add_zero,raw_rows δ hi]

theorem density_symm (K : ℕ) (δ lam : ℝ) (i j : ℕ) :
    density K δ lam i j = density K δ lam j i := by
  unfold density raw change
  rw [kernel_symm _ _ _ i j,add_comm (shift K i j)]

theorem density_zero (δ lam : ℝ) (h : i+j ≤ K) : density K δ lam i j = 0 := by
  unfold density raw change
  rw [kernel_support _ _ _ h,shift_near (by omega),shift_near (by omega)]
  simp [strip,not_lt.mpr h,not_lt.mpr (show j+i ≤ K by omega)]

theorem density_bounds (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hl : 0 ≤ lam)
    (hi : i ∈ Icc 1 K) (hj : j ∈ Icc 1 K) (h : K < i+j) :
    1-(12*δ+8*lam) ≤ density K δ lam i j ∧
      density K δ lam i j ≤ 1+(12*δ+8*lam)+bump K δ i+bump K δ j := by
  obtain ⟨h1,h2⟩ := raw_bounds hd hu hi hj h
  have hb : |change K i j| ≤ 8 := (abs_add_le _ _).trans
    (by linarith [shift_bound K i j,shift_bound K j i])
  unfold density
  constructor <;> linarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).1 hl,
    mul_le_mul_of_nonneg_left (abs_le.mp hb).2 hl]

theorem near_bound (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hl : 0 ≤ lam)
    (hi : i ∈ Icc 1 K) (hj : j ∈ Icc 1 K) (h : K < i+j)
    (hh : 25*(i+j) ≤ 26*K) :
    density K δ lam i j ≤ 1+12*δ+bump K δ i+bump K δ j - lam*strip K i j := by
  have hb : 0 ≤ strip K j i := by unfold strip; split <;> norm_num
  unfold density change
  rw [shift_near hh,shift_near (by omega)]
  linarith [(raw_bounds hd hu hi hj h).2,mul_nonneg hl hb]

theorem density_pos (hd : 0 ≤ δ) (hu : δ ≤ 1/1000000000)
    (hi : i ∈ Icc 1 K) (hj : j ∈ Icc 1 K) (h : K < i+j) :
    0 < density K δ (1/100000) i j := by
  have hb := (density_bounds hd (by linarith) (by norm_num : (0:ℝ) ≤ 1/100000) hi hj h).1
  linarith

end Sublinear
#print axioms Sublinear.density_rows
#print axioms Sublinear.density_symm
#print axioms Sublinear.density_zero
#print axioms Sublinear.density_bounds
#print axioms Sublinear.near_bound
#print axioms Sublinear.density_pos
