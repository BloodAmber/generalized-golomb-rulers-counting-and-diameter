import Diameter.Linear.BandGain
import Diameter.Linear.LowerRange
import Diameter.Linear.MomentSlack

noncomputable section
open Classical TourFiber Greedy Real
namespace LMGraph

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t b U) m

include ht in
theorem mass_slack (h30 : 30 ≤ K) (d q : ℕ) (B ξ : ℝ)
    (hd : K+4+U ≤ d) (hx : ξ ≤ 1/1000)
    (hm : ξ * ((K : ℝ)+3+U) ≤ (U : ℝ)+1) :
    (N).mass weight d q B ≤ (1-ξ) * (d - 1 : ℝ) := by
  have hd' : (K : ℝ)+4+U ≤ d := by exact_mod_cast hd
  by_cases h : 2*K+4 ≤ d
  · exact (upper_mass hK h30 ht b U m h q B).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  let u := d - (K+3)
  have hu : u ≤ K := by unfold u; omega
  have hu1 : 1 ≤ u := by unfold u; omega
  have he : K+3+u = d := by unfold u; omega
  have hl := lower_range_mass hK ht b U m hu hu1 q B
  rw [he] at hl
  exact hl.trans (le_trans (b := (1-ξ) * ((K : ℝ)+3+U)) (by linarith)
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))

include ht in
theorem intermediate (h30 : 30 ≤ K) (d q r B : ℕ) (ξ : ℝ)
    (hd : K+4+U ≤ d) (hcut : d < ((q+1)/2)*(K+3)) (hq : q ≤ m)
    (hb : 0 < b) (hB : 0 < B)
    (hu : ((r*q : ℕ) : ℝ)^2 / (b : ℝ)^2 ≤ 1/2)
    (hv : ((r*q : ℕ) : ℝ)^2 / B ≤ 1/2)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 1/1000)
    (hm : ξ * ((K : ℝ)+3+U) ≤ (U : ℝ)+1)
    (hj : 2 * ((q*(B^2+B)+2*q*r : ℕ) : ℝ) ≤ ξ * (d - 1 : ℝ)) :
    (Nat.card {s : (N).Experiment // ∃ x, (N).Reads x s ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) /
      Nat.card (N).Experiment ≤ 4 * exp (-(r : ℝ) * ξ / 2) :=
  intermediate_bound hK ht b U m d q r B ξ (by omega) hcut hq hb hB hu hv hx
    (by linarith) hj (mass_slack hK ht b U m h30 d q B ξ hd hx' hm)

#print axioms intermediate
end LMGraph
