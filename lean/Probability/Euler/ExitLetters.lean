import Probability.Euler.ExitExposure
import Foundations.Saturation
import Foundations.TwoCandidates

/-!
# Letter Sequences Along Greedy Exit-List Walks

For a balanced digraph `G`, vertex weights `w : V → ℕ`, and start vertex `root : V`,
`G.letters w root p` records the sequence of vertex weights visited along an edge
prefix `p`: starting with `w root`, followed by `w (G.dst e)` for each edge `e ∈ p`.

Under positivity of vertex weights (`∀ v, 0 < w v`) and the edge-sum lower bound
(`∀ e, T ≤ w (G.src e) + w (G.dst e)`), every prefix `p = (G.walk L root).take t`
of the deterministic greedy walk satisfies:
1. positivity of all entries in `G.letters w root p`,
2. the adjacent-sum condition `Saturation.AdjSumGe T (G.letters w root p)`,
3. strict monotonicity and 2-step skip for `Saturation.mark (G.letters w root p)`,
   plugging directly into `RulerLong.at_most_two` (`TwoCandidates.lean`).
-/

namespace LastExit
namespace BalancedDigraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : BalancedDigraph V E)

/-- Sequence of vertex weights visited by starting at `root` and traversing edges `p`. -/
def letters (w : V → ℕ) (root : V) (p : List E) : List ℕ :=
  w root :: p.map (fun e => w (G.dst e))

lemma letters_length (w : V → ℕ) (root : V) (p : List E) :
    (G.letters w root p).length = p.length + 1 := by
  simp [letters]

lemma letters_pos (w : V → ℕ) (root : V) (p : List E) (hw : ∀ v, 0 < w v) :
    ∀ y ∈ G.letters w root p, 0 < y := by
  intro y hy
  simp only [letters, List.mem_cons, List.mem_map] at hy
  rcases hy with rfl | ⟨e, _, rfl⟩
  · exact hw root
  · exact hw (G.dst e)

lemma isTrailFrom_take {v₀ v₁ : V} {es : List E}
    (htrail : G.IsTrailFrom v₀ v₁ es) (t : ℕ) :
    ∃ v', G.IsTrailFrom v₀ v' (es.take t) := by
  induction htrail generalizing t with
  | nil v =>
    exact ⟨v, by simpa using IsTrailFrom.nil v⟩
  | cons hsrc htail ih =>
    cases t with
    | zero => exact ⟨_, IsTrailFrom.nil _⟩
    | succ k =>
      obtain ⟨v', hv'⟩ := ih k
      exact ⟨v', IsTrailFrom.cons hsrc hv'⟩

lemma walk_take_isTrailFrom (L : G.ExitLists) (root : V) (t : ℕ) :
    ∃ v', G.IsTrailFrom root v' ((G.walk L root).take t) := by
  have hrem : ∀ u e, e ∈ (L u).val → G.src e = u :=
    fun u e he => ((L u).property.2 e).mp he
  have htrail := (G.walkAux_spec root (fun v => (L v).val) (Fintype.card E) hrem).1
  exact G.isTrailFrom_take htrail t

lemma letters_adjSumGe_of_isTrailFrom (w : V → ℕ) {T : ℕ}
    (hedge : ∀ e : E, T ≤ w (G.src e) + w (G.dst e))
    {v₀ v₁ : V} {p : List E} (htrail : G.IsTrailFrom v₀ v₁ p) :
    Saturation.AdjSumGe T (G.letters w v₀ p) := by
  induction htrail with
  | nil v =>
    simp [letters, Saturation.AdjSumGe]
  | @cons v₀ v₁ e es hsrc htail ih =>
    refine ⟨?_, ih⟩
    simpa [hsrc] using hedge e

/-- All letters along any prefix `(G.walk L root).take t` are positive when every
vertex has positive weight. -/
theorem walk_take_letters_pos (w : V → ℕ) (root : V) (L : G.ExitLists) (t : ℕ)
    (hw : ∀ v, 0 < w v) :
    ∀ y ∈ G.letters w root ((G.walk L root).take t), 0 < y :=
  G.letters_pos w root ((G.walk L root).take t) hw

/-- The letter sequence along any prefix `(G.walk L root).take t` satisfies the
adjacent-sum threshold `Saturation.AdjSumGe T` whenever every edge's endpoints have
weight sum at least `T`. -/
theorem walk_take_letters_adjSumGe (w : V → ℕ) (root : V) (L : G.ExitLists) (t : ℕ)
    {T : ℕ} (hedge : ∀ e : E, T ≤ w (G.src e) + w (G.dst e)) :
    Saturation.AdjSumGe T (G.letters w root ((G.walk L root).take t)) := by
  obtain ⟨v', htrail⟩ := G.walk_take_isTrailFrom L root t
  exact G.letters_adjSumGe_of_isTrailFrom w hedge htrail

/-- Strict monotonicity of `Saturation.mark` along `G.letters w root ((G.walk L root).take t)`,
in the exact form expected by `RulerLong.at_most_two`. -/
theorem walk_take_mark_strict_mono (w : V → ℕ) (root : V) (L : G.ExitLists) (t : ℕ)
    (hw : ∀ v, 0 < w v) :
    ∀ i j, i < j → j ≤ (G.letters w root ((G.walk L root).take t)).length →
      Saturation.mark (G.letters w root ((G.walk L root).take t)) i <
        Saturation.mark (G.letters w root ((G.walk L root).take t)) j :=
  fun _ _ hij hj =>
    Saturation.mark_strict_mono _ (G.walk_take_letters_pos w root L t hw) hij hj

/-- Two-step mark-skip lower bound along `G.letters w root ((G.walk L root).take t)`,
in the exact form expected by `RulerLong.at_most_two`. -/
theorem walk_take_mark_skip (w : V → ℕ) (root : V) (L : G.ExitLists) (t : ℕ)
    {T : ℕ} (hedge : ∀ e : E, T ≤ w (G.src e) + w (G.dst e)) :
    ∀ i, i + 2 ≤ (G.letters w root ((G.walk L root).take t)).length →
      Saturation.mark (G.letters w root ((G.walk L root).take t)) i + T ≤
        Saturation.mark (G.letters w root ((G.walk L root).take t)) (i + 2) :=
  Saturation.adjSumGe_iff_mark_skip.mp (G.walk_take_letters_adjSumGe w root L t hedge)

/-- Direct specialization of `RulerLong.at_most_two` (`TwoCandidates.lean`) to the
mark sequence of `G.letters w root ((G.walk L root).take t)`. -/
theorem walk_take_candidates_le_two (w : V → ℕ) (root : V) (L : G.ExitLists)
    (t d low high T : ℕ)
    (hw : ∀ v, 0 < w v)
    (hedge : ∀ e : E, T ≤ w (G.src e) + w (G.dst e))
    (hnarrow : high < low + T) :
    (RulerLong.candidates
      (Saturation.mark (G.letters w root ((G.walk L root).take t)))
      (G.letters w root ((G.walk L root).take t)).length d low high).length ≤ 2 :=
  RulerLong.at_most_two _ _ d low high T
    (G.walk_take_mark_strict_mono w root L t hw)
    (G.walk_take_mark_skip w root L t hedge)
    hnarrow

end BalancedDigraph
end LastExit

#print axioms LastExit.BalancedDigraph.walk_take_letters_pos
#print axioms LastExit.BalancedDigraph.walk_take_letters_adjSumGe
#print axioms LastExit.BalancedDigraph.walk_take_mark_strict_mono
#print axioms LastExit.BalancedDigraph.walk_take_mark_skip
#print axioms LastExit.BalancedDigraph.walk_take_candidates_le_two
