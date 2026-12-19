import Probability.Euler.ExitMean

noncomputable section
open Classical Finset RulerConcentration
namespace LastExit.BalancedDigraph
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : BalancedDigraph V E)

/-- The event is read in order from the distinguished edge. The denominator
counts all routings. In particular no connectivity assumption is needed. -/
theorem circuit_event_le (a : E) (P : List E → Prop) (Q : G.ExitLists → Prop)
    (h : ∀ L : G.ExitLists, (L (G.src a)).val.head? = some a →
      (G.walk L (G.src a)).length = Fintype.card E → P (G.walk L (G.src a)) → Q L) :
    (Nat.card {σ : G.EulerCircuit a // P (G.eulerCircuitToTour a σ).edges} : ℝ) /
      Nat.card G.SuccessorPerm ≤ G.uniformLists.prob Q := by
  let f := (G.eulerTourEquivEulerCircuit a).symm.trans
    (G.successfulRootedExitListsEquivEulerTour a).symm
  let A := {σ : G.EulerCircuit a // P (G.eulerCircuitToTour a σ).edges}
  have hwalk (σ : G.EulerCircuit a) :
      G.walk (f σ).val.val (G.src a) = (G.eulerCircuitToTour a σ).edges :=
    congrArg (fun T : G.EulerTour a => T.edges)
      ((G.successfulRootedExitListsEquivEulerTour a).apply_symm_apply (G.eulerCircuitToTour a σ))
  let inj : A → {L : G.ExitLists // Q L} := fun σ =>
    ⟨(f σ.val).val.val, h _ (f σ.val).val.property (f σ.val).property
      (by rw [hwalk]; exact σ.property)⟩
  have hinj : Function.Injective inj := by
    intro x y he
    exact Subtype.ext (f.injective (Subtype.ext (Subtype.ext (congrArg (fun L : {L : G.ExitLists // Q L} => L.val) he))))
  have hc := Nat.card_le_card_of_injective inj hinj
  have hd : Nat.card G.SuccessorPerm = Fintype.card G.ExitLists := by
    rw [Nat.card_eq_fintype_card, G.card_successorPerm, Fintype.card_pi]
    exact prod_congr rfl fun v _ => (G.card_exitList v).symm
  have heq : G.uniformLists.prob Q =
      (Nat.card {L : G.ExitLists // Q L} : ℝ) / Fintype.card G.ExitLists := by
    simp [FinProb.prob, uniformLists, Nat.card_eq_fintype_card, Fintype.card_subtype, div_eq_mul_inv]
  rw [hd, heq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

#print axioms circuit_event_le
end LastExit.BalancedDigraph
