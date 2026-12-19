import Probability.Circuits.MatrixTrees
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

noncomputable section
open Classical Finset Matrix
namespace TreeDerivative
variable {V : Type} [Fintype V] [DecidableEq V]

theorem det_line (A B : V → V → ℝ) :
    HasDerivAt (fun z : ℝ => (Matrix.of (z • B + A)).det)
      (∑ i, (Matrix.of (Function.update A i (B i))).det) 0 := by
  let M := (Matrix.detRowAlternating : (V → ℝ) [⋀^V]→ₗ[ℝ] ℝ).toMultilinearMap
  have terms (s : Finset V) (z : ℝ) :
      M (s.piecewise (z • B) A) = z^s.card * M (s.piecewise B A) := by
    have h := M.map_piecewise_smul (fun _ => z) (s.piecewise B A) s
    have e : s.piecewise (fun i => z • s.piecewise B A i) (s.piecewise B A) =
        s.piecewise (z • B) A := by
      funext i
      by_cases hi : i ∈ s <;> simp [hi]
    rw [e,prod_const,smul_eq_mul] at h
    exact h
  have h (s : Finset V) : HasDerivAt (fun z : ℝ => M (s.piecewise (z • B) A))
      (if s.card = 1 then M (s.piecewise B A) else 0) 0 := by
    simp_rw [terms]
    have d := (hasDerivAt_pow s.card (0:ℝ)).mul_const (M (s.piecewise B A))
    by_cases ho : s.card = 1
    · simpa [ho] using d
    by_cases hz : s.card = 0
    · simpa [hz] using d
    simpa [ho,zero_pow (show s.card - 1 ≠ 0 by omega)] using d
  change HasDerivAt (fun z : ℝ => M (z • B + A))
    (∑ i, M (Function.update A i (B i))) 0
  simp_rw [M.map_add_univ]
  have eq : (∑ s : Finset V, if s.card = 1 then M (s.piecewise B A) else 0) =
      ∑ i, M (Function.update A i (B i)) := by
    rw [← sum_filter]
    symm
    refine sum_bij (fun i _ => {i}) (by simp) (by simp) ?_ ?_
    · intro s hs
      obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_filter.mp hs).2
      exact ⟨i,mem_univ _,rfl⟩
    · intro i _
      congr 1
      funext j
      by_cases e : j = i
      · subst j; simp
      · simp [e]
  rw [← eq]
  exact HasDerivAt.sum (fun s _ => h s)

#print axioms det_line
end TreeDerivative

namespace LastExit.BalancedDigraph
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : BalancedDigraph V E)

theorem change_start {σ : G.SuccessorPerm} {x : E}
    (hx : ∀ e, ∃ n : ℕ, σ.val^[n] x = e) (y : E) :
    ∀ e, ∃ n : ℕ, σ.val^[n] y = e := by
  have hs := G.eulerCircuit_orbit_props (e₀ := x) ⟨σ,hx⟩
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp (hs.2.1 y)
  change σ.val^[i.val] x = y at hi
  have back : σ.val^[Fintype.card E - i.val] y = x := by
    rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel i.isLt.le]
    exact hs.2.2
  intro e
  obtain ⟨n,hn⟩ := hx e
  exact ⟨n+(Fintype.card E-i.val),by rw [Function.iterate_add_apply,back,hn]⟩

theorem trees_root (r s : V) : Nat.card (G.InTree r) = Nat.card (G.InTree s) := by
  obtain ⟨x,rfl⟩ := G.nonempty_out r
  obtain ⟨y,rfl⟩ := G.nonempty_out s
  let e : G.EulerCircuit x ≃ G.EulerCircuit y :=
    (Equiv.refl G.SuccessorPerm).subtypeEquiv (fun σ =>
      ⟨fun h => G.change_start h y,fun h => G.change_start h x⟩)
  have h := G.eulerCircuit_mul_prod_deg x
  rw [Fintype.card_congr e,G.eulerCircuit_mul_prod_deg y] at h
  have pos : 0 < Fintype.card G.SuccessorPerm := by
    rw [G.card_successorPerm]
    exact prod_pos fun _ _ => Nat.factorial_pos _
  simp only [Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_right pos h.symm

def lapRows (i : V) := ∑ e : G.Out i, (unitRow i - unitRow (G.dst e.val))
def degreeRows (i : V) := (G.deg i : ℝ) • unitRow i

theorem tree_derivative (r : V) :
    HasDerivAt (fun z : ℝ => (Matrix.of (z • G.degreeRows + G.lapRows)).det)
      ((∑ i, (G.deg i : ℝ)) * Nat.card (G.InTree r)) 0 := by
  have e (i : V) : (Matrix.of (Function.update G.lapRows i (G.degreeRows i))).det =
      (G.deg i : ℝ) * Nat.card (G.InTree r) := by
    rw [G.trees_root r i, ← G.directed_tree]
    have eq : Matrix.of (Function.update G.lapRows i (G.degreeRows i)) =
        (Matrix.of (G.rootedLaplacian i)).updateRow i ((G.deg i : ℝ) • unitRow i) := by
      ext j k
      by_cases h : j = i
      · subst j; simp [degreeRows]
      · simp [h,lapRows,rootedLaplacian,Matrix.updateRow,Function.update_of_ne]
    rw [eq,Matrix.det_updateRow_smul]
    have fix : (Matrix.of (G.rootedLaplacian i)).updateRow i (unitRow i) =
        Matrix.of (G.rootedLaplacian i) := by
      ext j k
      by_cases h : j = i
      · subst j; simp [rootedLaplacian]
      · simp [h,Matrix.updateRow,Function.update_of_ne]
    rw [fix]
  have h := TreeDerivative.det_line G.lapRows G.degreeRows
  simp_rw [e,← sum_mul] at h
  exact h

#print axioms tree_derivative
end LastExit.BalancedDigraph
