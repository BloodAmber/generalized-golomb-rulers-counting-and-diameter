import Probability.Paths.TourHits

noncomputable section
open Classical Finset
namespace TourFiber

/-- A partition of the allowed pairs of a simple directed graph into
rectangles. The distinguished arc is alone in its rectangle. -/
structure Rectangles (V C : Type) where
  edge : V → V → Prop
  key : V → V → C
  cross : ∀ {i j k l}, edge i j → edge k l → key i j = key k l →
    edge i l ∧ key i l = key i j
  root : V
  loop : edge root root
  fixed : ∀ {j}, edge root j → key root j = key root root → j = root

namespace Rectangles
variable {V C : Type} (G : Rectangles V C)
abbrev Arc := {e : V × V // G.edge e.1 e.2}

def color (e : G.Arc) := G.key e.val.1 e.val.2

def network (m : ℕ) [NeZero m] : Network (ZMod m) G.Arc G.Arc V C where
  next := Equiv.addRight 1
  root := 0
  orbit := by
    intro p
    have it (k : ℕ) : (Equiv.addRight (1 : ZMod m))^[k] 0 = (k : ZMod m) := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih]; simp
    exact ⟨p.val, (it _).trans (ZMod.natCast_zmod_val p)⟩
  src := fun e => e.val.1
  dst := fun e => e.val.2
  row := G.color
  col := G.color
  block := G.key
  rectangle := fun e f h => (G.cross e.property f.property h).2
  anchor := ⟨(G.root,G.root),G.loop⟩
  fixed := by
    intro e h k
    rcases e with ⟨⟨i,j⟩,he⟩
    change i = G.root at h
    subst i
    exact Subtype.ext (Prod.ext rfl (G.fixed he k))

variable (m : ℕ) [NeZero m]
theorem allowed_iff (v w : V) :
    (G.network m).allowed v w ↔ G.edge v w := by
  constructor
  · rintro ⟨e,f,rfl,rfl,h⟩
    exact (G.cross e.property f.property h).1
  · intro h
    exact ⟨⟨(v,w),h⟩, ⟨(v,w),h⟩, rfl,rfl,rfl⟩

variable [Fintype V]
/-- Swapping the two free coordinates embeds row/column choices into
the block. This accounts for the cancellation in the trace estimate. -/
theorem balanced : (G.network m).BalancedCells := by
  intro v w
  let R := {e : G.Arc // (e.val.1, G.color e) = (v,G.key v w)}
  let S := {e : G.Arc // (e.val.2, G.color e) = (w,G.key v w)}
  let T := {e : G.Arc // G.color e = G.key v w}
  have keyR (a : R) : G.color a.val = G.key v w := congrArg Prod.snd a.property
  have keyS (a : S) : G.color a.val = G.key v w := congrArg Prod.snd a.property
  let swap (p : R × S) : T :=
    let h := G.cross p.2.val.property p.1.val.property
      ((keyS p.2).trans (keyR p.1).symm)
    ⟨⟨(p.2.val.val.1,p.1.val.val.2),h.1⟩, h.2.trans (keyS p.2)⟩
  change Nat.card R * Nat.card S ≤ Nat.card T
  rw [← Nat.card_prod]
  apply Nat.card_le_card_of_injective swap
  intro p q h
  have e : (p.2.val.val.1,p.1.val.val.2) = (q.2.val.val.1,q.1.val.val.2) :=
    congrArg (fun z : T => z.val.val) h
  have ef := congrArg Prod.fst e
  have es := congrArg Prod.snd e
  apply Prod.ext
  · exact Subtype.ext (Subtype.ext (Prod.ext
      ((congrArg Prod.fst p.1.property).trans (congrArg Prod.fst q.1.property).symm)
      es))
  · exact Subtype.ext (Subtype.ext (Prod.ext ef
      ((congrArg Prod.fst p.2.property).trans (congrArg Prod.fst q.2.property).symm)))

#print axioms balanced
#print axioms allowed_iff
end Rectangles
end TourFiber
