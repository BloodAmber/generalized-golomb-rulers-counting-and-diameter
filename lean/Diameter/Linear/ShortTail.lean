import Diameter.Linear.Frozen
import Probability.Paths.MatchBounds

noncomputable section
open Classical Finset TourFiber Greedy
namespace LMGraph

variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U : ℕ)
local notation "G" => graph hK t b U
local notation "I" => incoming (t:=t) hK b U
local notation "O" => outgoing (t:=t) hK b U

def overload (u : ℕ) := Match.level (eligible (t:=t) hK b U u)
  (triple hK b U u) (I) (O) (max 1 (2*u))

include ht in
theorem dense_tail {u : ℕ} (hu : u ≤ K) (hu1 : 1 ≤ u) :
    ((overload (t:=t) hK b U u).card : ℝ) ≤ Nat.card (Maps (I) (O)) *
      Real.exp (-(u:ℝ)/12) :=
  Match.dense_bound (I) (O) (eligible (t:=t) hK b U u) (triple (t:=t) hK b U u)
    (fun x _ => triple_unique (t:=t) hK b U u x) u (triple_mean hK ht b U hu hu1)

include ht in
theorem sparse_tail {u : ℕ} (hu : 4*u ≤ K) :
    ((overload (t:=t) hK b U u).card : ℝ) ≤ Nat.card (Maps (I) (O)) *
      ((u:ℝ)^2 / (K / 2 : ℝ))^4 :=
  Match.sparse_bound (I) (O) (eligible (t:=t) hK b U u) (ordinary (t:=t) hK b U u)
    (triple (t:=t) hK b U u) (fun x _ => triple_unique (t:=t) hK b U u x)
    u (K / 2 : ℝ) (by positivity) (ordinary_room hK ht b U hu)
    (eligible_size hK ht b U (by omega)) (extra_size (t:=t) hK b U u) (filter_subset _ _)

#print axioms sparse_tail
#print axioms dense_tail
end LMGraph
