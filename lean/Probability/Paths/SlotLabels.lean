import Probability.Paths.PathMoment
import Mathlib.Tactic

noncomputable section
open Classical Finset
namespace TourFiber
variable {U D O I V C P X Y : Type}

abbrev Picks (f : U → Y) (g : X → Y) :=
  {e : U ↪ X // ∀ u, g (e u) = f u}

theorem picks_bound [Fintype U] [Fintype X] (f : U → Y) (g : X → Y) :
    Nat.card (Picks f g) ≤ ∏ u, Nat.card {x // g x = f u} := by
  let F : Picks f g → ((u : U) → {x // g x = f u}) :=
    fun e u => ⟨e.val u, e.property u⟩
  have hinj : Function.Injective F := by
    intro a b h
    apply Subtype.ext
    ext u
    exact congrArg Subtype.val (congrFun h u)
  have h := Nat.card_le_card_of_injective F hinj
  simpa only [Nat.card_eq_fintype_card, Fintype.card_pi] using h

namespace Network
variable (N : Network P O I V C)

abbrev Labels (x y : U → V) :=
  Picks (fun u => (x u,N.block (x u) (y u))) N.outColor ×
  Picks (fun u => (y u,N.block (x u) (y u))) N.inColor

def toTrace {x y : U → V} (a b : D ↪ U) (l : N.Labels x y) : Trace O I U D :=
  ⟨l.1.val,l.2.val,a,b⟩

variable [Fintype O] [Fintype I] [Fintype U]
def cellSize (c : C) := Nat.card {o // N.row o = c}

def BalancedCells : Prop :=
  ∀ v w, Nat.card {o // N.outColor o = (v,N.block v w)} *
    Nat.card {i // N.inColor i = (w,N.block v w)} ≤ N.cellSize (N.block v w)

/-- Fixed cells have one slot per side. Inside a randomized square of
side b, each pair of endpoint colors has b choices on each side, matched
by a cell size of b². The labels themselves must be injective. -/
theorem labels_bound (hc : N.BalancedCells) (x y : U → V) :
    Nat.card (N.Labels x y) ≤ ∏ u, N.cellSize (N.block (x u) (y u)) := by
  rw [Labels, Nat.card_prod]
  refine (Nat.mul_le_mul (picks_bound _ _) (picks_bound _ _)).trans ?_
  rw [← prod_mul_distrib]
  exact prod_le_prod' (fun u _ => hc (x u) (y u))

#print axioms labels_bound

/-- Positions are actual arcs of the circuit. The two embeddings encode
only internal steps, so no successor is requested after the last arc. -/
abbrev Occurs (w : P → V) (x y : U → V) (a b : D ↪ U) :=
  {p : U ↪ P // (∀ u, w (p u) = x u) ∧ (∀ u, w (N.next (p u)) = y u) ∧
    (∀ d, N.next (p (a d)) = p (b d))}

omit [Fintype U] in
theorem occurrences_le [Fintype P] {w : P → V} {s : N.Experiment}
    (h : N.Reads w s) (x y : U → V) (a b : D ↪ U) :
    Nat.card (N.Occurs w x y a b) ≤
      Nat.card {l : N.Labels x y // N.Matches (N.toTrace a b l) s} := by
  obtain ⟨e,_,src,step⟩ := h
  have dst (p : P) : N.dst (s.1.val (e p)) = w (N.next p) := by
    rw [← s.2.property, step, src]
  have cell (p : P) : N.row (e p) = N.block (w p) (w (N.next p)) := by
    rw [← src p, ← dst p]
    exact (N.rectangle _ _ (s.1.property _).symm).symm
  let label (p : N.Occurs w x y a b) : N.Labels x y :=
    (⟨p.val.trans e.toEmbedding, fun u => by
      change (N.src (e (p.val u)), N.row (e (p.val u))) = _
      rw [src,cell,p.property.1,p.property.2.1]⟩,
     ⟨(p.val.trans e.toEmbedding).trans s.1.val.toEmbedding, fun u => by
      change (N.dst (s.1.val (e (p.val u))),N.col (s.1.val (e (p.val u)))) = _
      rw [dst,s.1.property,cell,p.property.1,p.property.2.1]⟩)
  have ok (p : N.Occurs w x y a b) : N.Matches (N.toTrace a b (label p)) s := by
    refine ⟨fun _ => rfl, fun d => ?_⟩
    exact (step _).trans (congrArg e (p.property.2.2 d))
  apply Nat.card_le_card_of_injective (fun p => ⟨label p, ok p⟩)
  intro p q hp
  apply Subtype.ext
  ext u
  exact e.injective (congrArg (fun l : {l : N.Labels x y // N.Matches (N.toTrace a b l) s} =>
    l.val.1.val u) hp)

#print axioms occurrences_le
end Network
end TourFiber
