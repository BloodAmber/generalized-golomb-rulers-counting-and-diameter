import Counting.Complements.MatchJoint

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut

lemma stage_lt_succ_iff (T j x : ℕ) :
    stage T x < j + 1 ↔ x ≤ j ∨ T - j ≤ x := by
  unfold stage
  omega

lemma mem_early_succ_iff (T j x : ℕ) (w : Word) :
    x ∈ early T (j + 1) w ↔ x ∈ w ∧ (x ≤ j ∨ T - j ≤ x) := by
  simp [early, stage_lt_succ_iff]

lemma early_succ_pad (T j : ℕ) (w : Word) :
    early T (j + 1) (w ++ [T + 2]) = early T (j + 1) w ++ [T + 2] := by
  have hst : stage T (T + 2) < j + 1 := by
    unfold stage
    omega
  simp [early, List.filter_append, hst]

lemma chunk_early_mem {T j x : ℕ} {L : Word} (hl : chunk T j L)
    (hx : x ∈ early T (j + 1) L) :
    x = j ∨ x = T - j := by
  obtain ⟨hmem, hst⟩ := (mem_early_succ_iff T j x L).mp hx
  have hlate := hl.1 x hmem
  unfold late at hlate
  omega

lemma trail_early_layout {T i j a : ℕ} {A w : Word} {C : List Word}
    (hij : i ≤ j + 1) (g : Fee) (h : Layout T i a A C w) :
    trail g a (early T (j + 1) w) =
      fixed g T i a A +
      (C.map (fun L => inside g (early T (j + 1) L))).sum +
      (List.zipWith (fun ab L => rim g ab.1 ab.2 (early T (j + 1) L))
        (ports T i a A) C).sum := by
  induction h with
  | nil => simp [early, trail, fixed, ports]
  | @gap a b A L w C hb hr hl ht ih =>
    have hsb : stage T b < j + 1 := by
      unfold late at hb
      unfold stage
      omega
    have hea : early T (j + 1) (L ++ b :: w) =
        early T (j + 1) L ++ b :: early T (j + 1) w := by
      unfold early
      rw [List.filter_append, List.filter_cons_of_pos (by simpa using hsb)]
    rw [hea, trail_gap, ih, fixed, if_pos hr, ports, if_pos hr,
      List.map_cons, List.sum_cons, List.zipWith_cons_cons, List.sum_cons]
    dsimp only
    omega
  | @shut a b A w C hb hr hab ht ih =>
    have hsb : stage T b < j + 1 := by
      unfold late at hb
      unfold stage
      omega
    have hea : early T (j + 1) (b :: w) = b :: early T (j + 1) w := by
      unfold early
      rw [List.filter_cons_of_pos (by simpa using hsb)]
    rw [hea, trail, ih, fixed, if_neg hr, ports, if_neg hr]
    omega

def projRimMatrix {K t : ℕ} (g : Fee) (i j : ℕ) (w : Population K t)
    (x y : Fin (matrix i w).n) : ℕ :=
  let ab := (ports (K + 2) i (K + 4) (anchors i w)).get
    (Fin.cast (ports_length (spec i w)).symm x)
  rim g ab.1 ab.2 (early (K + 2) (j + 1) ((parts i w).get y))

def projCore {K t : ℕ} (g : Fee) (i j : ℕ) (w : Population K t) : ℕ :=
  fixed g (K + 2) i (K + 4) (anchors i w) +
    ((parts i w).map (fun L => inside g (early (K + 2) (j + 1) L))).sum

lemma watch_proj_trail_le {K t i j : ℕ} (hi : 2 * i ≤ K + 2) (hij : i ≤ j + 1)
    (g : Fee) (w : Population K t) (σ : Shuffle (matrix i w).n) :
    watch (fun v : Population K t =>
        trail g (K + 4) (early (K + 2) (j + 1) v.val ++ [K + 4])) i w σ =
      projCore g i j w + score (projRimMatrix g i j w) σ := by
  rw [watch, dif_pos hi]
  have hl : Layout (K + 2) i (K + 4) (anchors i w) (reorder (parts i w) (extend σ))
      ((move hi (extend σ) w).val ++ [K + 4]) := (movable hi (extend σ) w).choose_spec
  rw [← early_succ_pad (K + 2) j, trail_early_layout hij g hl,
    ((reorder_perm (parts i w) (extend σ)).map
      (fun L => inside g (early (K + 2) (j + 1) L))).sum_eq,
    reorder_score _ _ (ports_length (spec i w))]
  change projCore g i j w + ∑ x : Fin (matrix i w).n,
      projRimMatrix g i j w x (extend σ (matrix i w).n x) =
    projCore g i j w + score (projRimMatrix g i j w) σ
  simp [extend, score]

lemma watch_proj_trail {K t j : ℕ} (hj : 2 * j ≤ K + 2)
    (g : Fee) (w : Population K t) (σ : Shuffle (matrix j w).n) :
    watch (fun v : Population K t =>
        trail g (K + 4) (early (K + 2) (j + 1) v.val ++ [K + 4])) j w σ =
      projCore g j j w + score (projRimMatrix g j j w) σ :=
  watch_proj_trail_le hj (Nat.le_succ j) g w σ

def edgeFee (x y : ℕ) : Fee := fun a b => if a = x ∧ b = y then 1 else 0

lemma inside_edgeFee (x y : ℕ) (w : Word) :
    inside (edgeFee x y) w = edges x y w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b l =>
      rw [inside, trail, edges]
      exact congrArg (_ + ·) ih

lemma trail_edgeFee {T x y : ℕ} (hx : x ≠ T + 2) (hy : y ≠ T + 2) (w : Word) :
    trail (edgeFee x y) (T + 2) (w ++ [T + 2]) = edges x y w := by
  rw [padded (edgeFee x y) (fun b => by simp [edgeFee, hx.symm])
    (fun a => by simp [edgeFee, hy.symm]), inside_edgeFee]

lemma watch_proj_edges_le {K t i j x y : ℕ} (hi : 2 * i ≤ K + 2) (hij : i ≤ j + 1)
    (hx : x ≠ K + 4) (hy : y ≠ K + 4) (w : Population K t) (σ : Shuffle (matrix i w).n) :
    watch (fun v : Population K t => edges x y (early (K + 2) (j + 1) v.val)) i w σ =
      projCore (edgeFee x y) i j w + score (projRimMatrix (edgeFee x y) i j w) σ := by
  have hfun : (fun v : Population K t => edges x y (early (K + 2) (j + 1) v.val)) =
      (fun v : Population K t =>
        trail (edgeFee x y) (K + 4) (early (K + 2) (j + 1) v.val ++ [K + 4])) := by
    funext v
    exact (trail_edgeFee (T := K + 2) hx hy (early (K + 2) (j + 1) v.val)).symm
  rw [hfun]
  exact watch_proj_trail_le hi hij (edgeFee x y) w σ

lemma watch_proj_edges {K t j x y : ℕ} (hj : 2 * j ≤ K + 2)
    (hx : x ≠ K + 4) (hy : y ≠ K + 4) (w : Population K t) (σ : Shuffle (matrix j w).n) :
    watch (fun v : Population K t => edges x y (early (K + 2) (j + 1) v.val)) j w σ =
      projCore (edgeFee x y) j j w + score (projRimMatrix (edgeFee x y) j j w) σ :=
  watch_proj_edges_le hj (Nat.le_succ j) hx hy w σ

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.trail_early_layout
#print axioms SlotMatch.Cut.watch_proj_trail_le
#print axioms SlotMatch.Cut.watch_proj_trail
#print axioms SlotMatch.Cut.watch_proj_edges_le
#print axioms SlotMatch.Cut.watch_proj_edges
