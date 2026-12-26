import Counting.Complements.MatchResample
import Counting.Complements.StableBounds

namespace SlotMatch
open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
noncomputable section
namespace Cut

lemma cost_le {K t i : ℕ} (hk : 2 ≤ K) (ht : t ≤ K) (hi : 0 < i) (hu : 2*i ≤ K+2) :
    avg (validWords (K+2) (gaps K t)) (pairTest (K+2) i (cost (K+2) i)) ≤ 2 := by
  rcases i with _ | j
  · omega
  have hr : 0 < ComplementPairs.Stage.room (K+2) (j+1) (gaps K t) := by
    rw [room_eq t (by omega)]
    omega
  rw [stage_mean (sorted K t) (greedyList_pos _ _ _) (proposals_pos K t) hi hu hr,
    portion_eq t (by omega) (by omega)]
  exact (bounds (by omega) (by omega) ht).2.1

end Cut
end
end SlotMatch
#print axioms SlotMatch.Cut.cost_le
