import Counting.Optimal.AboveShort
import Diameter.Linear.ShortEvent

noncomputable section
open Classical Finset TourFiber Greedy Real LMGraph
namespace LMScale

lemma low_error {x k u v : ℝ} (hx : 100000 ≤ x) (hk : x^120 = k) (hu : 0 ≤ u)
    (hs : u ≤ x) (hv : 0 ≤ v) (hv' : v ≤ x^102) :
    (u^2 / (k/2))^4 ≤ 1 / (k^3 * (v+1)) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hk0 : 0 < k := hk ▸ pow_pos hx0 _
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : v + 1 ≤ 2*x^102 := by linarith [one_le_pow₀ (n:=102) hx1]
  have h2 : 32*x^110 ≤ k := by
    have h := le_self_pow₀ hx1 (by decide : (10:ℕ) ≠ 0)
    rw [← hk]
    linarith [mul_le_mul_of_nonneg_right (show 32 ≤ x^10 by linarith)
      (show 0 ≤ x^110 by positivity)]
  calc
    _ ≤ (x^2)^4 * (k^3 * (2*x^102)) := by gcongr
    _ = (32*x^110) * k^3 / 16 := by ring
    _ ≤ k * k^3 / 16 := by gcongr
    _ = _ := by ring

lemma high_error {K u U : ℕ} (hk : 30 ≤ K) (hv : U ≤ K)
    (hl : 12000000 ≤ log K) (hs : base K < u) :
    exp (-(u:ℝ)/12) ≤ 1 / ((K : ℝ)^3 * (U+1)) := by
  have hk' : (30 : ℝ) ≤ K := by exact_mod_cast hk
  have hv' : (U : ℝ) ≤ K := by exact_mod_cast hv
  have h : -(u:ℝ)/12 ≤ -(5*log K) := by nlinarith [base_large K hl]
  refine (exp_le_exp.mpr h).trans ?_
  have he : exp (5*log K) = (K : ℝ)^5 := by
    have hp : (0 : ℝ) < K := by positivity
    simpa [exp_log hp] using exp_nat_mul (log K) 5
  rw [exp_neg, he, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  rw [show (K : ℝ)^5 = (K : ℝ)^3*K^2 by ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t (blocks K) (cutoff K)) m

include ht in
theorem scaled_short (h30 : 30 ≤ K) (hl : 12000000 ≤ log K) (u : ℕ) (hu : u ≤ cutoff K) :
    (Nat.card {s : (N).Experiment // fails hK (blocks K) (cutoff K) m (K+3+u) s} : ℝ) /
      Nat.card (N).Experiment ≤ 1 / ((K : ℝ)^3 * (cutoff K + 1)) := by
  have hx : 100000 ≤ base K := by nlinarith [base_large K hl]
  have hx1 : 1 ≤ base K := by linarith
  have hk := base_pow K (by omega)
  have hv : (cutoff K : ℝ) ≤ base K ^ 102 := Nat.floor_le (by positivity)
  have hv' : cutoff K ≤ K := by
    have hh := hv.trans (pow_le_pow_right₀ hx1 (by decide : 102 ≤ 120))
    rw [hk] at hh
    exact_mod_cast hh
  refine marginal (fun s : (N).Experiment => fails hK (blocks K) (cutoff K) m (K+3+u) s)
    (overload (t:=t) hK (blocks K) (cutoff K) u) _ (by positivity)
    (short_event hK (blocks K) (cutoff K) m hu (hu.trans hv')) ?_
  by_cases hs : (u : ℝ) ≤ base K
  · have h4 : 4*u ≤ K := by
      have h := pow_le_pow_right₀ hx1 (by decide : 2 ≤ 120)
      exact_mod_cast (show 4*(u:ℝ) ≤ K by nlinarith)
    exact (sparse_tail hK ht (blocks K) (cutoff K) h4).trans
      (mul_le_mul_of_nonneg_left (low_error hx hk (by positivity) hs (by positivity) hv)
        (Nat.cast_nonneg _))
  · have hu1 : 1 ≤ u := by exact_mod_cast (show (1:ℝ) ≤ u by linarith)
    exact (dense_tail hK ht (blocks K) (cutoff K) (hu.trans hv') hu1).trans
      (mul_le_mul_of_nonneg_left (high_error h30 hv' hl (lt_of_not_ge hs)) (Nat.cast_nonneg _))

#print axioms scaled_short
end LMScale
