import Probability.Paths.ReadEvent
import Probability.Euler.LMBEST

noncomputable section
open Classical TourFiber LastExit Greedy
namespace LMGraph

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U : ℕ)
local notation "G" => graph hK t b U
variable (m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t b U) m

theorem lm_long_tail (hm : m = K*(K+1)/2+t) (p : Maps (G).color (G).color)
    {M d : ℕ} (hM : (paired hK b U ht p).multiplicityBound weight M)
    (hd : K+1 < d) :
    (Nat.card {r : Maps (N).dst (N).src // ∃ x, (N).Reads x (p,r) ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) /
      Nat.card (Maps (N).dst (N).src) ≤
    Real.exp (-(d : ℝ) + (1 + (Real.exp 1 - 1) *
      (((2 * M : ℕ) : ℝ) * (Fintype.card (Vertex K t) * (1 + Real.log K))))) := by
  let D := paired hK b U ht p
  have hcard : m = Fintype.card (G).Arc := by
    rw [← Nat.card_eq_fintype_card, arc_card hK ht]; exact hm
  have hc := (N).read_event_le p D rfl (fun _ => rfl) hcard rfl (fun _ => rfl)
    weight (fun xs => d-1 ≤ (segSums xs).count d)
  rw [Nat.card_congr ((N).routes p D rfl (fun _ => rfl))]
  rw [show -(d : ℝ) + (1 + (Real.exp 1 - 1) *
      (((2 * M : ℕ) : ℝ) * (Fintype.card (Vertex K t) * (1 + Real.log K)))) =
      -((d-1:ℕ):ℝ) + (Real.exp 1 - 1) *
      (((2 * M : ℕ) : ℝ) * (Fintype.card (Vertex K t) * (1 + Real.log K))) by
        rw [Nat.cast_sub (by omega),Nat.cast_one];ring]
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
    (D.long_tail weight (N).anchor d (d-1) (low := 2) (high := K+2) (T := K+3)
      (fun _ => Nat.succ_pos _) ?_ (by omega) hM ?_ (by omega) ?_ ?_)
  · intro v
    have hv := v.isLt
    unfold weight num
    split_ifs at hv <;> omega
  · intro e
    have he : edge e.val.1 (p.val e).val.2 :=
      ((G).cross e.property (p.val e).property (p.property e).symm).1
    change K + 3 ≤ weight e.val.1 + weight (p.val e).val.2
    unfold edge num at he
    unfold weight num
    omega
  · intro v
    change Fintype.card {e : (G).Arc // e.val.1 = v} ≤ K
    rw [← Nat.card_eq_fintype_card, out_degree hK ht]
    split <;> omega
  · change K - 1 + 1 + 1 < d
    omega

#print axioms lm_long_tail
end LMGraph
