import Probability.Euler.DistanceEdges
import Probability.Euler.CircuitEvent
import Probability.Euler.ExitLetters
import Foundations.SegmentEnd

noncomputable section
open Classical Finset Saturation Greedy
namespace LastExit.BalancedDigraph
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : BalancedDigraph V E)

def targetsAt (w : V → ℕ) (root : V) (d : ℕ) (p : List E) :=
  G.distanceEdges w root d p (G.letters w root p)

lemma letters_sources (w : V → ℕ) {r s : V} {p : List E} (h : G.IsTrailFrom r s p) :
    G.letters w r p = p.map (fun e => w (G.src e)) ++ [w s] := by
  induction h with
  | nil => rfl
  | @cons v u e es hs _ ih =>
    change w v :: G.letters w (G.dst e) es = _
    rw [ih]
    simp [hs]

lemma hit_count (w : V → ℕ) (root : V) (d : ℕ) (hw : ∀ v, 0 < w v)
    (hd : w root < d) (L : G.ExitLists) (n : ℕ) (hn : n ≤ (G.walk L root).length) :
    ((segSums (G.letters w root ((G.walk L root).take n))).count d : ℝ) =
      ∑ t ∈ range n, G.hit root (G.targetsAt w root d) t L := by
  induction n with
  | zero => simp [letters, segSums, prefixSums, hd.ne, Ne.symm hd.ne]
  | succ n ih =>
    let p := (G.walk L root).take n
    let e := (G.walk L root)[n]'hn
    have he : (G.walk L root)[n]? = some e := List.getElem?_eq_getElem hn
    have ha : e ∈ G.available root p := by
      have hs := G.hist_next_src_and_not_mem root n p L e rfl he
      have hc : G.current root p = G.prefixEnd root p := by
        unfold current prefixEnd
        cases p.getLast? <;> rfl
      exact mem_filter.mpr ⟨mem_univ _, hc.symm ▸ hs⟩
    have hstep : G.letters w root ((G.walk L root).take (n+1)) =
        G.letters w root p ++ [w (G.dst e)] := by
      rw [List.take_add_one, he]
      simp only [letters, p, Option.toList_some, List.map_append, List.map_cons, List.map_nil,
        List.cons_append]
    rw [sum_range_succ, hstep, count_append_one _ _ _ (G.letters_pos w root p hw),
      Nat.cast_add, ← ih (by omega)]
    congr 1
    unfold hit
    rw [he]
    simp [targetsAt, distanceEdges, ha, ← show p = (G.walk L root).take n from rfl,
      apply_ite Nat.cast]

#print axioms hit_count

/-- Uniform routing probability of a single circuit violating the linear
distance constraint at d. All outgoing orders, including the first, are
random in the larger space used for domination. -/
theorem long_tail (w : V → ℕ) (a : E) (d threshold : ℕ) {low high T M K : ℕ}
    (hp : ∀ v, 0 < w v) (hw : ∀ v, low ≤ w v ∧ w v ≤ high)
    (hn : high < low + T) (hm : G.multiplicityBound w M)
    (hedge : ∀ e, T ≤ w (G.src e) + w (G.dst e))
    (hK : 1 ≤ K) (hdeg : ∀ v, G.deg v ≤ K) (hd : w (G.src a) < d) :
    (Nat.card {σ : G.EulerCircuit a //
      threshold ≤ (segSums ((G.eulerCircuitToTour a σ).edges.map (fun e => w (G.src e)))).count d} : ℝ) /
      Nat.card G.SuccessorPerm ≤
    Real.exp (-(threshold : ℝ) + (Real.exp 1 - 1) *
      (((2 * M : ℕ) : ℝ) * (Fintype.card V * (1 + Real.log K)))) := by
  let r := G.src a
  let targets := G.targetsAt w r d
  have bound := G.exit_tail r targets (B := 2*M) hK hdeg
    (fun _ _ he => (mem_filter.mp he).1)
    (fun t L => G.distanceEdges_card w r d _ _ hw hn hm
      (G.walk_take_letters_pos w r L t hp) (G.walk_take_letters_adjSumGe w r L t hedge)) threshold
  refine le_trans (G.circuit_event_le a
    (fun es => threshold ≤ (segSums (es.map (fun e => w (G.src e)))).count d) _ ?_) bound
  intro L _ hlen hbad
  change (threshold : ℝ) ≤ ∑ t ∈ range (Fintype.card E), G.hit r (G.targetsAt w r d) t L
  change (G.walk L r).length = Fintype.card E at hlen
  rw [← G.hit_count w r d hp hd L _ hlen.ge, ← hlen, List.take_length]
  obtain ⟨s, hs⟩ := G.walk_take_isTrailFrom L r (G.walk L r).length
  rw [List.take_length] at hs
  rw [G.letters_sources w hs, count_append_one _ _ _ (by
    intro y hy
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hy
    exact hp _)]
  exact_mod_cast Nat.le_trans hbad (Nat.le_add_right _ _)

#print axioms long_tail
end LastExit.BalancedDigraph
