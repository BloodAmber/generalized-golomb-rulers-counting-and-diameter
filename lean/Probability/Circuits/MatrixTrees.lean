import Probability.Circuits.TreeIndicator
import Probability.Euler.TourBEST
import Probability.Euler.LastExit
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

noncomputable section
open Classical Matrix Finset
namespace LastExit.BalancedDigraph
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : BalancedDigraph V E) (r : V)

def unitRow (v : V) : V → ℝ := fun j => if v = j then 1 else 0
def rootedLaplacian (i : V) : V → ℝ :=
  if i = r then unitRow r else ∑ e : G.Out i, (unitRow i - unitRow (G.dst e.val))

def rowTerm (i : V) (u : i ≠ r → G.Out i) : V → ℝ :=
  if h : i = r then unitRow r else unitRow i - unitRow (G.dst (u h).val)

theorem row_sum (i : V) :
    G.rootedLaplacian r i = ∑ u : i ≠ r → G.Out i, G.rowTerm r i u := by
  by_cases hi : i = r
  · letI : IsEmpty (i ≠ r) := ⟨fun h => h hi⟩
    simp [rootedLaplacian,rowTerm,hi]
  · let e : (i ≠ r → G.Out i) ≃ G.Out i :=
      ⟨fun u => u hi,fun x _ => x,fun _ => rfl,fun _ => rfl⟩
    rw [rootedLaplacian,if_neg hi]
    exact (Fintype.sum_equiv e _ _ (fun u => by simp [rowTerm,hi,e])).symm

theorem rooted_expansion :
    (Matrix.of (G.rootedLaplacian r)).det =
      ∑ u : G.OutChoice r, (Matrix.of (fun i => G.rowTerm r i (u i))).det := by
  let F := (Matrix.detRowAlternating : (V → ℝ) [⋀^V]→ₗ[ℝ] ℝ).toMultilinearMap
  rw [funext (G.row_sum r)]
  exact F.map_sum (G.rowTerm r)

#print axioms rooted_expansion

theorem directed_tree :
    (Matrix.of (G.rootedLaplacian r)).det = (Nat.card (G.InTree r) : ℝ) := by
  have h (u : G.OutChoice r) :
      (Matrix.of (fun i => G.rowTerm r i (u i))).det =
        if G.IsInTree u then (1:ℝ) else 0 := by
    have eq : Matrix.of (fun i => G.rowTerm r i (u i)) =
        TreeIndicator.treeMatrix r (G.parent u) := by
      ext i j
      by_cases e : i = r
      · subst i; simp [rowTerm,unitRow,TreeIndicator.treeMatrix]
      · simp [rowTerm,unitRow,TreeIndicator.treeMatrix,parent,e]
    rw [eq]
    rw [TreeIndicator.det_treeMatrix r (G.parent u) (by simp [parent])]
    unfold IsInTree
    split_ifs <;> rfl
  rw [G.rooted_expansion]
  simp_rw [h]
  rw [InTree,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

#print axioms directed_tree
end LastExit.BalancedDigraph

namespace TourFiber.Network
open LastExit
variable {m : ℕ} [NeZero m] {V O I C : Type}
variable [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O] [Fintype I]

theorem conditional_det (N : Network (ZMod m) O I V C)
    (p : Maps N.row N.col) (G : BalancedDigraph V O)
    (hs : G.src = N.src) (hd : ∀ o, G.dst o = N.dst (p.val o))
    (hm : m = Fintype.card O) (hz : N.root = 0) (hn : ∀ z, N.next z = z+1) :
    (Nat.card {r : Maps N.dst N.src // ∃ w, N.Reads w (p,r)} : ℝ) *
        (∏ v, (G.deg v : ℝ)) =
      (Matrix.of (G.rootedLaplacian (N.src N.anchor))).det * Nat.card (Maps N.dst N.src) := by
  rw [G.directed_tree]
  exact_mod_cast N.conditional_count p G hs hd hm hz hn

#print axioms conditional_det
end TourFiber.Network
