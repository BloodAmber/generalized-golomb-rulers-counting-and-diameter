import Probability.Euler.ExitMean
import Probability.Euler.ExitBudget

noncomputable section
open Classical Finset RulerConcentration
namespace LastExit.BalancedDigraph
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : BalancedDigraph V E)

/-- An adaptive set of at most B unused exits, sampled under uniform exit lists.
The walk need not exhaust the graph. -/
theorem exit_tail (root : V) (targets : List E → Finset E) {K B : ℕ}
    (hK : 1 ≤ K) (hdeg : ∀ v, G.deg v ≤ K)
    (hsub : ∀ p, targets p ⊆ G.available root p)
    (hsize : ∀ t L, (targets ((G.walk L root).take t)).card ≤ B) (u : ℝ) :
    G.uniformLists.prob (fun L =>
      u ≤ ∑ t ∈ range (Fintype.card E), G.hit root targets t L) ≤
      Real.exp (-u + (Real.exp 1 - 1) * (B * (Fintype.card V * (1 + Real.log K)))) := by
  let c (p : List E) := (B : ℝ) * (1 / (G.available root p).card)
  let r (t : ℕ) (L : G.ExitLists) := c ((G.walk L root).take t)
  let v := (B : ℝ) * (Fintype.card V * (1 + Real.log K))
  have budget (L : G.ExitLists) : ∑ t ∈ range (Fintype.card E), r t L ≤ v := by
    dsimp [r, c, v]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (G.walk_exit_budget_nat L root hK hdeg) (by positivity)
  have h := joint_tail_bound_exp G.uniformLists (G.history root) (G.hit root targets) r
    (b := 1) (lam := 1) (u := u) (v := v) zero_lt_one zero_le_one (Fintype.card E)
    (fun t _ => G.hit_adapted root targets t)
    (fun _ _ _ _ he => congrArg c he)
    (fun t _ L => (G.hit_range root targets t L).1)
    (fun t _ L => (G.hit_range root targets t L).2)
    (by
      intro t _ L hpos
      let p := (G.walk L root).take t
      have hs : G.current root p = G.prefixEnd root p := by
        unfold current prefixEnd
        cases p.getLast? <;> rfl
      refine (G.adaptive_mean root t p (G.available root p) ?_ targets (hsub p) hpos).trans ?_
      · intro e he
        rw [← hs]
        exact (mem_filter.mp he).2
      · change _ ≤ c p
        unfold c
        rw [← mul_div_assoc, mul_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hsize t L) (by positivity))
  simpa only [budget, and_true, psi_one, neg_mul, one_mul] using h

#print axioms exit_tail
end LastExit.BalancedDigraph
