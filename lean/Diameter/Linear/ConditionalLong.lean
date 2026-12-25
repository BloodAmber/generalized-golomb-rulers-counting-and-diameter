import Probability.Circuits.AllLayers
import Diameter.Linear.PolynomialLong

noncomputable section
open Classical TourFiber Greedy Real AllLayers
namespace LMGraph

lemma conditional_bound {a b n k s : ℝ} (hk : 0 < k) (hn : 0 < n)
    (hb : 0 ≤ b) (hs' : s ≤ k^2)
    (h : 1 ≤ 2*s*(b/n)) (ha : a/n ≤ 6/k^4) :
    a/b ≤ 12/k^2 := by
  have hp : 0 < b := lt_of_le_of_ne hb (by rintro rfl; norm_num at h)
  have h' : 1 ≤ 2*k^2*(b/n) :=
    h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ hn] at h'
  rw [div_le_div_iff₀ hn (by positivity)] at ha
  rw [div_le_div_iff₀ hp (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < k^2 by positivity)
  nlinarith

variable {K t : ℕ} (hK : 4 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph (weaker hK) t b U) m

include ht in
theorem conditional_long (hm : m = K*(K+1)/2+t) (D : ℕ)
    (hl : 30 ≤ log K) (hd : 20 * K * (log K)^2 ≤ (D : ℝ)) :
    (Nat.card {s : (N).Experiment // ∃ d ≥ D, ∃ x, (N).Reads x s ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) /
      Nat.card {s : (N).Experiment // ∃ w, (N).Reads w s} ≤ 12 / (K : ℝ)^2 := by
  have hs : K*(K+1)/2 ≤ K^2 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 2)]
    nlinarith
  exact conditional_bound (by positivity) (space_pos (weaker hK) ht b U m)
    (by positivity) (by exact_mod_cast hs)
    (uniform_lower (weaker hK) ht b U m hm) (polynomial_long hK ht b U m hm D hl hd)

#print axioms conditional_long
end LMGraph
