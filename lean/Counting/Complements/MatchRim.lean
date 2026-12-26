import Counting.Complements.MatchWatch

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut

lemma trail_layout {T i a : ℕ} {A w : Word} {C : List Word} (g : Fee)
    (h : Layout T i a A C w) :
    trail g a w = fixed g T i a A + (C.map (inside g)).sum +
      (List.zipWith (fun ab L => rim g ab.1 ab.2 L) (ports T i a A) C).sum := by
  induction h with
  | nil => simp [trail, fixed, ports]
  | gap hb hr hl ht ih =>
    rw [trail_gap, ih, fixed, if_pos hr, ports, if_pos hr,
      List.map_cons, List.sum_cons, List.zipWith_cons_cons, List.sum_cons]
    dsimp only
    omega
  | shut hb hr hab ht ih =>
    rw [trail, ih, fixed, if_neg hr, ports, if_neg hr]
    omega

def rimMatrix {K t : ℕ} (g : Fee) (i : ℕ) (w : Population K t)
    (x y : Fin (matrix i w).n) : ℕ :=
  let ab := (ports (K+2) i (K+4) (anchors i w)).get
    (Fin.cast (ports_length (spec i w)).symm x)
  rim g ab.1 ab.2 ((parts i w).get y)

def core {K t : ℕ} (g : Fee) (i : ℕ) (w : Population K t) : ℕ :=
  fixed g (K+2) i (K+4) (anchors i w) + ((parts i w).map (inside g)).sum

lemma watch_trail {K t i : ℕ} (hi : 2*i ≤ K+2) (g : Fee) (w : Population K t)
    (σ : Shuffle (matrix i w).n) :
    watch (fun v : Population K t => trail g (K+4) (v.val++[K+4])) i w σ =
      core g i w + score (rimMatrix g i w) σ := by
  rw [watch, dif_pos hi]
  have hl : Layout (K+2) i (K+4) (anchors i w) (reorder (parts i w) (extend σ))
      ((move hi (extend σ) w).val++[K+4]) := (movable hi (extend σ) w).choose_spec
  rw [trail_layout g hl, ((reorder_perm (parts i w) (extend σ)).map (inside g)).sum_eq,
    reorder_score _ _ (ports_length (spec i w))]
  change core g i w + ∑ x : Fin (matrix i w).n,
      rimMatrix g i w x (extend σ (matrix i w).n x) =
    core g i w + score (rimMatrix g i w) σ
  simp [extend, score]

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.watch_trail
