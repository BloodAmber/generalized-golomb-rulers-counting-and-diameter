import Diameter.Linear.LinearMoment
import Probability.Circuits.AllLayers

noncomputable section
open Classical TourFiber Greedy Real
namespace LMGraph

lemma loss_two (a : ℕ) (D : ℝ) (h : (a : ℝ)^2 / D ≤ 1/2) :
    loss a D ≤ 2 := by
  unfold loss
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

lemma moment_slack (n z W ξ : ℝ) (r d j : ℕ)
    (hz : 0 < z) (hW : 0 ≤ W) (hx : 0 ≤ ξ) (_hx' : ξ ≤ 1) (hd : 1 < d)
    (hj : 2 * (j : ℝ) ≤ ξ * (d - 1 : ℝ))
    (hw : W ≤ (1-ξ) * (d - 1 : ℝ))
    (hm : n * ((d - 1 - j : ℕ) : ℝ)^r ≤ z * (4 * W^r)) :
    n / z ≤ 4 * exp (-(r : ℝ) * ξ / 2) := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hj' : (j : ℝ) < d-1 := by nlinarith
  have hjn : j < d-1 := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact hj'
  have hpos : 0 < ((d-1-j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjn
  have hbound : W ≤ exp (-ξ/2) * ((d-1-j : ℕ) : ℝ) := by
    refine hw.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (-ξ/2)) hpos.le))
    rw [Nat.cast_sub hjn.le, Nat.cast_sub (by omega), Nat.cast_one]
    nlinarith [mul_nonneg hx (Nat.cast_nonneg (α := ℝ) j)]
  have hp := pow_le_pow_left₀ hW hbound r
  rw [mul_pow, ← exp_nat_mul, show (r : ℝ) * (-ξ/2) = -(r : ℝ) * ξ / 2 by ring] at hp
  rw [div_le_iff₀ hz]
  apply le_of_mul_le_mul_right _ (pow_pos hpos r)
  exact hm.trans (by nlinarith [mul_le_mul_of_nonneg_left hp hz.le])

#print axioms moment_slack

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t b U) m

include ht in
theorem intermediate_bound (d q r B : ℕ) (ξ : ℝ)
    (hd : 1 < d) (hcut : d < ((q+1)/2)*(K+3)) (hq : q ≤ m) (hb : 0 < b) (hB : 0 < B)
    (hu : ((r*q : ℕ) : ℝ)^2 / (b : ℝ)^2 ≤ 1/2)
    (hv : ((r*q : ℕ) : ℝ)^2 / B ≤ 1/2)
    (hx : 0 ≤ ξ) (hx' : ξ ≤ 1)
    (hj : 2 * ((q*(B^2+B)+2*q*r : ℕ) : ℝ) ≤ ξ * (d - 1 : ℝ))
    (hw : (N).mass weight d q B ≤ (1-ξ) * (d - 1 : ℝ)) :
    (Nat.card {s : (N).Experiment // ∃ x, (N).Reads x s ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) /
      Nat.card (N).Experiment ≤ 4 * exp (-(r : ℝ) * ξ / 2) := by
  have hW : 0 ≤ (N).mass weight d q B := by
    unfold Network.mass Network.pathWeight
    exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  refine moment_slack _ _ _ _ _ _ _ (AllLayers.space_pos hK ht b U m) hW hx hx' hd hj hw ?_
  have h := linear_moment hK ht b U m d q r B (by omega) hcut hq hb hB
    (by linarith) (by linarith)
  rw [Nat.sub_sub (d-1), Nat.cast_pow] at h
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
    (pow_nonneg hW _)) (by positivity))
  have h0 : 0 ≤ loss (r*q) B := by unfold loss; exact inv_nonneg.mpr (by linarith)
  exact (mul_le_mul (loss_two _ _ hu) (loss_two _ _ hv) h0 (by norm_num)).trans (by norm_num)

#print axioms intermediate_bound
end LMGraph
