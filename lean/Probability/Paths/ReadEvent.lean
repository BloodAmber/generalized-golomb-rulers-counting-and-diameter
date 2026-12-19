import Probability.Euler.TourBEST
import Probability.Euler.LongTail

noncomputable section
open Classical LastExit Greedy
namespace TourFiber.Network
variable {m : ℕ} [NeZero m] {V O I C : Type}
variable [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
variable (N : Network (ZMod m) O I V C)
  (p : Maps N.row N.col) (G : BalancedDigraph V O)
  (hs : G.src = N.src) (hd : ∀ o, G.dst o = N.dst (p.val o))
  (hm : m = Fintype.card O) (hz : N.root = 0) (hn : ∀ z, N.next z = z+1)

def readGaps (w : V → ℕ) (x : ZMod m → V) :=
  List.ofFn (fun i : Fin m => w (x (i.val : ZMod m)))

include hs hd hm hz hn in
theorem read_event_le [Fintype I] (w : V → ℕ) (P : List ℕ → Prop) :
    Nat.card {r : Maps N.dst N.src // ∃ x, N.Reads x (p,r) ∧ P (readGaps w x)} ≤
    Nat.card {σ : G.EulerCircuit N.anchor //
      P ((G.eulerCircuitToTour N.anchor σ).edges.map (fun e => w (G.src e)))} := by
  let f := N.routes p G hs hd
  let A := {r : Maps N.dst N.src // ∃ x, N.Reads x (p,r) ∧ P (readGaps w x)}
  let g (r : A) : G.EulerCircuit N.anchor :=
    ⟨f r.val, (N.reads_iff p G hs hd hm hz hn r.val).mp (by
      obtain ⟨x,hx,_⟩ := r.property
      exact ⟨x,hx⟩)⟩
  have hg (r : A) : P ((G.eulerCircuitToTour N.anchor (g r)).edges.map (fun e => w (G.src e))) := by
    obtain ⟨x, ⟨e, he, hx, step⟩, hP⟩ := r.property
    have horb (i : ℕ) : (f r.val).val^[i] N.anchor = e (i : ZMod m) := by
      induction i with
      | zero => simp [← hz, he]
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih, Nat.cast_succ, ← hn]
        exact step _
    suffices (G.eulerCircuitToTour N.anchor (g r)).edges.map (fun e => w (G.src e)) =
        readGaps w x by rwa [this]
    apply List.ext_getElem
    · simp [readGaps, BalancedDigraph.eulerCircuitToTour, hm.symm]
    · intro i hi hj
      simp only [List.getElem_map, BalancedDigraph.eulerCircuitToTour, List.getElem_ofFn, readGaps]
      change w (G.src ((f r.val).val^[i] N.anchor)) = w (x (i : ZMod m))
      rw [horb, hs, hx]
  refine Nat.card_le_card_of_injective (fun r : A => ⟨g r, hg r⟩) ?_
  intro x y h
  have hxy : g x = g y := Subtype.mk.inj h
  exact Subtype.ext (f.injective (congrArg Subtype.val hxy))

#print axioms read_event_le
end TourFiber.Network
