import Counting.Complements.MatchOverlap

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

def jump (b k : ℕ) : ℝ := if k ≤ b then 1 else 0

def flux (m : ℝ) (b : ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  (k:ℝ) * poisson m k * f (2*b+2-k)

lemma reflected_point {m a : ℝ} {b : ℕ} (hm : 1 ≤ m) (hb : m ≤ b)
    (hu : (b:ℝ) ≤ m+3) (hl : 0 ≤ a) (ha : a ≤ 1)
    (f : ℕ → ℝ) (hz : f 0 = 0)
    (he : ∀ y : ℕ, m * f (y+1) - y * f y = jump b y - a)
    (hd : ∀ y, |f (y+1)-f y| ≤ 2/m) (hf : ∀ y, |f y| ≤ 7/√m) (k : ℕ) :
    |(1-jump b k-a)*poisson m k + (flux m b f (k+1)-flux m b f k)| ≤
      (|m-k| *(2/m) + 49/√m)*poisson m k := by
  have hp : 0 < m := by linarith
  have pk := pois_pos hp k
  by_cases hk : k ≤ 2*b+1
  · let y := 2*b+1-k
    have hy : (y:ℝ) + k = 2*b+1 := by exact_mod_cast (show y+k=2*b+1 by unfold y; omega)
    have hj : 1-jump b k = jump b y := by
      unfold jump y
      split_ifs <;> first | omega | norm_num
    have ee : (1-jump b k-a)*poisson m k + (flux m b f (k+1)-flux m b f k) =
        ((m-k)*(f (y+1)-f y)+(2*m-(y+k))*f y)*poisson m k := by
      rw [hj,← he,flux,flux,pois_step,show 2*b+2-(k+1)=y by unfold y; omega,
        show 2*b+2-k=y+1 by unfold y; omega]
      ring
    rw [ee,abs_mul,abs_of_pos pk]
    apply mul_le_mul_of_nonneg_right _ pk.le
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hd y) (abs_nonneg _)
    · rw [abs_mul,hy,show (49:ℝ)/√m=7*(7/√m) by ring]
      exact mul_le_mul (abs_le.mpr ⟨by linarith,by linarith⟩) (hf y)
        (abs_nonneg _) (by norm_num)
  · have h : (2:ℝ)*b+1 < k := by exact_mod_cast (show 2*b+1<k by omega)
    rw [flux,flux,show 2*b+2-(k+1)=0 by omega,show 2*b+2-k=0 by omega,hz,
      mul_zero,mul_zero,sub_zero,add_zero,abs_mul,abs_of_pos pk]
    apply mul_le_mul_of_nonneg_right _ pk.le
    have hc : |1-jump b k-a| ≤ 1 := by
      rw [jump,if_neg (by omega : ¬k ≤ b)]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    refine hc.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith [neg_le_abs (m-k)]
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.reflected_point
