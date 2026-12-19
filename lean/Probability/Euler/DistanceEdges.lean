import Probability.Euler.ExitTail
import Foundations.TwoCandidates
import Foundations.Saturation

noncomputable section
open Classical Finset Saturation
namespace LastExit.BalancedDigraph
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : BalancedDigraph V E)

def distanceEdges (w : V → ℕ) (root : V) (d : ℕ) (p : List E) (g : List ℕ) : Finset E :=
  (G.available root p).filter fun e =>
    ∃ i ≤ g.length, mark g i + d = mark g g.length + w (G.dst e)

def multiplicityBound (w : V → ℕ) (M : ℕ) : Prop :=
  ∀ v x, (univ.filter fun e => G.src e = v ∧ w (G.dst e) = x).card ≤ M

theorem distanceEdges_card (w : V → ℕ) (root : V) (d : ℕ) (p : List E) (g : List ℕ)
    {low high T M : ℕ} (hw : ∀ v, low ≤ w v ∧ w v ≤ high)
    (hn : high < low + T) (hm : G.multiplicityBound w M)
    (hp : ∀ y ∈ g, 0 < y) (ha : AdjSumGe T g) :
    (G.distanceEdges w root d p g).card ≤ 2 * M := by
  let C := RulerLong.candidates (mark g) g.length d low high
  have hC : C.length ≤ 2 := RulerLong.at_most_two _ _ _ _ _ T
    (fun _ _ hij hj => mark_strict_mono g hp hij hj)
    (adjSumGe_iff_mark_skip.mp ha) hn
  let A (i : ℕ) := univ.filter fun e => G.src e = G.current root p ∧
    w (G.dst e) = mark g i + d - mark g g.length
  have hsub : G.distanceEdges w root d p g ⊆ C.toFinset.biUnion A := by
    intro e he
    obtain ⟨h, i, hi, heq⟩ := mem_filter.mp he
    have hv := hw (G.dst e)
    refine mem_biUnion.mpr ⟨i, ?_, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.1, ?_⟩⟩
    · simp [C, RulerLong.candidates]
      omega
    · omega
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ ∑ i ∈ C.toFinset, (A i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ C.toFinset, M := sum_le_sum fun _ _ => hm _ _
    _ ≤ 2 * M := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (C.toFinset_card_le.trans hC)

#print axioms distanceEdges_card
end LastExit.BalancedDigraph
