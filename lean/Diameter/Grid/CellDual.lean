import Diameter.Grid.CellProgram

noncomputable section
namespace RulerGrid
open Finset Real
variable {h k W m : ℕ} {A : Finset ℕ} {c p : ℝ}

theorem point_bound (hh : 0 < h) (hw : 0 < W) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hc : 0 ≤ c) (ha : ∀ x ∈ A, x+h ≤ m*W*h)
    (hf : ∀ d ≥ h, (pairs A d:ℝ) ≤ c*(d:ℝ)^p)
    {q : ℕ → ℝ} {b : ℝ} (hq : ∀ k ∈ Ico 1 W, 0 ≤ q k)
    (hb : ∀ P ∈ patterns W, (P.card:ℝ) ≤ b + ∑ k ∈ Ico 1 W, q k*(pairs P k:ℝ)) :
    (A.card:ℝ) ≤ b*m + c*h*(h:ℝ)^p*(∑ k ∈ Ico 1 W, q k*(k:ℝ)^p) +
      ∑ d ∈ Ico 1 (2*h), (pairs A d:ℝ) := by
  obtain ⟨w,hw',ht,hn⟩ := grid_program hh hw hp hp' hc ha hf
  have hd := dual_bound hw' hq hb
  rw [ht,hn] at hd
  exact (removed A _).trans (add_le_add_right hd _)

def jitterMean (A : Finset ℕ) (h d : ℕ) :=
  energy A (fun k => kernel h d k) / (h:ℝ)^2

theorem jitter_mean_le (hh : 0 < h) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hc : 0 ≤ c) (hf : ∀ k : ℕ, 0 < k → (pairs A k:ℝ) ≤ c*h*(h:ℝ)^p*(k:ℝ)^p)
    {d : ℕ} (hd : 0 < d) : jitterMean A h d ≤ c*(d:ℝ)^p := by
  let S := Icc 1 (A.sup id)
  have hs : ∀ x ∈ A, ∀ y ∈ A, x < y → y-x ∈ S := by
    intro x _ y hy hxy
    have hy' : y ≤ A.sup id := le_sup (f:=id) hy
    exact mem_Icc.mpr (by omega)
  rw [jitterMean,regroup A _ S hs,div_le_iff₀ (by positivity)]
  have ht := mul_le_mul_of_nonneg_left (jitter_bound hh hd hp hp' S)
    (show 0 ≤ c*h*(h:ℝ)^p by positivity)
  rw [div_rpow (by positivity) (by positivity),mul_sum] at ht
  apply le_trans _ (ht.trans_eq ?_)
  · apply sum_le_sum
    intro k hk
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf _ (mem_Icc.mp hk).1) (kernel_nn _ _ _)
  · have hh' : 0 < (h:ℝ)^p := by positivity
    field_simp
    ring

end RulerGrid
#print axioms RulerGrid.point_bound
#print axioms RulerGrid.jitter_mean_le
