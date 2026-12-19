import Probability.Circuits.TreeDerivative

noncomputable section
open Finset
namespace FullLayer

def factor (j : ℕ) (z : ℝ) := z+1 - (-1:ℝ)^j / ((j:ℝ)+1)

def ratio (k : ℕ) : ℝ := if k % 2 = 0 then 1+1/(k:ℝ) else 1

theorem telescoping (k : ℕ) :
    (∏ j : Fin k, factor (j.val+1) 0) = ratio (k+1) := by
  induction k with
  | zero => simp [ratio]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    change (∏ j : Fin k, factor (j.val+1) 0) * factor (k+1) 0 = ratio (k+1+1)
    rw [ih]
    by_cases he : (k+1) % 2 = 0
    · have hpow : (-1:ℝ)^(k+1) = 1 := Even.neg_one_pow (Nat.even_iff.mpr he)
      simp only [factor,hpow,ratio,if_pos he,if_neg (show (k+1+1)%2 ≠ 0 by omega)]
      push_cast
      field_simp
    · have hpow : (-1:ℝ)^(k+1) = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
      simp [factor,hpow,ratio,he,show (k+1+1)%2 = 0 by omega]
      ring

theorem derivative (K : ℕ) (hk : 1 ≤ K) :
    HasDerivAt (fun z : ℝ => ∏ j : Fin K, factor j.val z) (ratio K) 0 := by
  cases K with
  | zero => omega
  | succ k =>
    let g := fun z : ℝ => ∏ j : Fin k, factor (j.val+1) z
    have hg : DifferentiableAt ℝ g 0 := by
      unfold g factor
      fun_prop
    have h := (hasDerivAt_id' (0:ℝ)).mul hg.hasDerivAt
    have h0 : g 0 = ratio (k+1) := telescoping _
    have eq : (fun z : ℝ => ∏ j : Fin (k+1), factor j.val z) = fun z => z*g z := by
      funext z
      rw [Fin.prod_univ_succ]
      simp [factor,g]
    rw [eq]
    simpa only [h0,one_mul,zero_mul,add_zero] using h

#print axioms derivative
end FullLayer
