import Probability.Circuits.AveragedTree
import Probability.Paths.Rectangles
import Probability.Circuits.MatrixTrees

noncomputable section
open Classical AveragedTree LastExit LastExit.BalancedDigraph Finset
namespace TourFiber

/-- No distinguished cell or restriction on the row containing the root. -/
structure GridPartition (V C : Type) where
  edge : V → V → Prop
  key : V → V → C
  cross : ∀ {i j k l}, edge i j → edge k l → key i j = key k l →
    edge i l ∧ key i l = key i j
  root : V

namespace GridPartition
variable {V C : Type} (G : GridPartition V C)
abbrev Arc := {e : V × V // G.edge e.1 e.2}
def color (e : G.Arc) := G.key e.val.1 e.val.2
def HasRow (c : C) (i : V) := ∃ j, G.edge i j ∧ G.key i j = c
def HasCol (c : C) (j : V) := ∃ i, G.edge i j ∧ G.key i j = c
abbrev Row (c : C) := {i // G.HasRow c i}
abbrev Col (c : C) := {j // G.HasCol c j}
abbrev Grid := (c : C) → Pairing (G.Row c) (G.Col c)

theorem fill {c : C} {i j : V} (hi : G.HasRow c i) (hj : G.HasCol c j) :
    G.edge i j ∧ G.key i j = c := by
  obtain ⟨l,e,h⟩ := hi
  obtain ⟨k,f,g⟩ := hj
  have s := G.cross e f (h.trans g.symm)
  exact ⟨s.1,s.2.trans h⟩

def cell (c : C) : {e : G.Arc // G.color e = c} ≃ G.Row c × G.Col c where
  toFun e := (⟨e.val.val.1,_,e.val.property,e.property⟩,⟨e.val.val.2,_,e.val.property,e.property⟩)
  invFun p := ⟨⟨(p.1.val,p.2.val),(G.fill p.1.property p.2.property).1⟩,
    (G.fill p.1.property p.2.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def grids : Maps G.color G.color ≃ G.Grid :=
  (fibers G.color G.color).trans (Equiv.piCongrRight fun c => (G.cell c).permCongr)

def rowAt (c : C) (i : V) : Option (G.Row c) :=
  if h : G.HasRow c i ∧ i ≠ G.root then some ⟨i,h.1⟩ else none

theorem row_inj (c : C) (i j : V) (a : G.Row c)
    (hi : G.rowAt c i = some a) (hj : G.rowAt c j = some a) : i = j := by
  unfold rowAt at hi hj
  split at hi <;> split at hj <;> try contradiction
  exact congrArg Subtype.val ((Option.some.inj hi).trans (Option.some.inj hj).symm)

variable [DecidableEq V]
def colVector (c : C) (j : G.Col c) : V → ℝ := unitRow j.val

variable [Fintype V] [Fintype C]
def diff (p : Maps G.color G.color) (e : G.Arc) : V → ℝ :=
  unitRow e.val.2 - unitRow (p.val e).val.2

def outCell {i : V} {c : C} (hi : G.HasRow c i) :
    G.Col c ≃ {e : {a : G.Arc // a.val.1 = i} // G.color e.val = c} where
  toFun j := ⟨⟨⟨(i,j.val),(G.fill hi j.property).1⟩,rfl⟩,(G.fill hi j.property).2⟩
  invFun e := ⟨e.val.val.val.2,_,e.val.val.property,e.property⟩
  left_inv _ := rfl
  right_inv e := by
    rcases e with ⟨⟨⟨⟨i,j⟩,h⟩,rfl⟩,k⟩
    rfl

#print axioms grids

omit [Fintype C] in
theorem block_row (p : Maps G.color G.color) (i : V) (hr : i ≠ G.root) (c : C) :
    delta (G.rowAt c) (G.colVector c) (G.grids p c) i =
      ∑ e : {e : {a : G.Arc // a.val.1 = i} // G.color e.val = c}, G.diff p e.val.val := by
  by_cases h : G.HasRow c i
  · simp only [delta,rowAt,dif_pos (And.intro h hr),changeRow]
    exact Fintype.sum_equiv (G.outCell h) _ _ (fun j => rfl)
  · haveI : IsEmpty {e : {a : G.Arc // a.val.1 = i} // G.color e.val = c} := by
      constructor
      rintro ⟨⟨⟨⟨k,j⟩,he⟩,rfl⟩,hc⟩
      exact h ⟨j,he,hc⟩
    simp [delta,rowAt,h]

def lap (p : Maps G.color G.color) (i : V) : V → ℝ :=
  if i = G.root then unitRow G.root else
    ∑ e : {a : G.Arc // a.val.1 = i}, (unitRow i - unitRow (p.val e.val).val.2)

def baseMap : Maps G.color G.color := ⟨Equiv.refl _,fun _ => rfl⟩

theorem lap_eq (p : Maps G.color G.color) :
    G.lap p = (∑ c, delta (G.rowAt c) (G.colVector c) (G.grids p c)) + G.lap G.baseMap := by
  funext i
  rw [Pi.add_apply,Finset.sum_apply]
  by_cases hr : i = G.root
  · subst i; simp [delta,rowAt,lap]
  simp_rw [G.block_row p i hr]
  rw [Fintype.sum_fiberwise (fun e : {a : G.Arc // a.val.1 = i} => G.color e.val)
    (fun e => G.diff p e.val),lap,lap,if_neg hr,if_neg hr,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [diff,baseMap,Equiv.refl_apply]
  abel

#print axioms lap_eq

private theorem transport {ι β W : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    [Fintype W] {S T : β → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
    (A : ι → ι → ℝ) (row : (i : β) → ι → Option (S i))
    (inj : ∀ u i j a, row u i = some a → row u j = some a → i = j)
    (F : (i : β) → T i → ι → ℝ) (e : W ≃ ((i : β) → Pairing (S i) (T i)))
    (M : W → ι → ι → ℝ) (he : ∀ w, M w = (∑ i, delta (row i) (F i) (e w i)) + A) :
    (∑ w, (Matrix.of (M w)).det) = Fintype.card W * (Matrix.of A).det := by
  rw [Fintype.card_congr e, ← rectangles_average A row inj F]
  exact Fintype.sum_equiv e _ _ (fun w => by rw [he])


theorem determinant_mean :
    (∑ p : Maps G.color G.color, (Matrix.of (G.lap p)).det) =
      Fintype.card (Maps G.color G.color) * (Matrix.of (G.lap G.baseMap)).det := by
  exact transport (S:=G.Row) (T:=G.Col) (G.lap G.baseMap) G.rowAt G.row_inj
    G.colVector G.grids G.lap G.lap_eq

#print axioms determinant_mean
end GridPartition

namespace Rectangles
variable {V C : Type} (G : Rectangles V C)

def partition : GridPartition V C := ⟨G.edge,G.key,@G.cross,G.root⟩
def baseMap : Maps G.color G.color := G.partition.baseMap
def lap [DecidableEq V] [Fintype V] (p : Maps G.color G.color) :=
  G.partition.lap p

theorem determinant_mean [DecidableEq V] [Fintype V] [Fintype C] :
    (∑ p : Maps G.color G.color, (Matrix.of (G.lap p)).det) =
      Fintype.card (Maps G.color G.color) * (Matrix.of (G.lap G.baseMap)).det :=
  G.partition.determinant_mean

end Rectangles
end TourFiber
