import Probability.Concentration.ExpUnion
import Diameter.Linear.LMLong

noncomputable section
open Classical TourFiber LastExit Greedy
namespace LMGraph

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U : ℕ)
local notation "G" => graph hK t b U
variable (m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t b U) m

theorem all_long_tail (hm : m = K*(K+1)/2+t) (p : Maps (G).color (G).color)
    {M D : ℕ} (hM : (paired hK b U ht p).multiplicityBound weight M)
    (hD : K+1 < D) :
    (Nat.card {r : Maps (N).dst (N).src // ∃ d ≥ D, ∃ x, (N).Reads x (p,r) ∧
      d-1 ≤ (segSums (Network.readGaps weight x)).count d} : ℝ) /
      Nat.card (Maps (N).dst (N).src) ≤
    2 * Real.exp (-(D : ℝ) + (1 + (Real.exp 1 - 1) *
      (((2 * M : ℕ) : ℝ) * (Fintype.card (Vertex K t) * (1 + Real.log K))))) := by
  exact RulerConcentration.exp_union (fun d r => ∃ x, (N).Reads x (p,r) ∧
    d-1 ≤ (segSums (Network.readGaps weight x)).count d) D _
    fun _ hd => lm_long_tail hK ht b U m hm p hM (hD.trans_le hd)

#print axioms all_long_tail
end LMGraph
