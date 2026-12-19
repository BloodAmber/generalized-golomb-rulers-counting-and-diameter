import Probability.Circuits.FullLayer
import Probability.Circuits.PartialTrees
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section
open Classical Matrix Finset TourFiber LastExit LastExit.BalancedDigraph LMGraph FullLayer
namespace PartialTrees
variable {K t : ℕ}

theorem initial (hK : 2 ≤ K) (b U : ℕ) :
    (M K 1).det = (Nat.card ((base hK b U).InTree (top hK 0)) : ℝ) := by
  let G := base hK b U
  let r : Vertex K 0 := ⟨0,by change 0 < K; omega⟩
  rw [G.trees_root _ r, ← G.directed_tree]
  have eq : M K 1 = Matrix.of (G.rootedLaplacian r) := by
    ext i j
    by_cases hi : i = r
    · have hz : i.val = 0 := by rw [hi]
      have hh : ¬(K + 1 < (i.val + 1) + (j.val + 1) ∨
          K+1 = (i.val+1)+(j.val+1) ∧ 1 < i.val+1) := by omega
      simp only [M,of_apply,if_neg hh,hz,rootedLaplacian,if_pos hi,unitRow]
      simp [hi]; omega
    · have hp : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      have hh : (K + 1 < (i.val+1)+(j.val+1) ∨
          K+1 = (i.val+1)+(j.val+1) ∧ 1 < i.val+1) ↔ K ≤ i.val+j.val+1 := by omega
      simp only [M,of_apply,hh,rootedLaplacian,if_neg hi,Finset.sum_apply,Pi.sub_apply,
        sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
      rw [FullLayer.targets hK b U]
      change _ = (G.deg i : ℝ) * unitRow i j - _
      rw [FullLayer.deg]
      by_cases e : i = j <;> simp [unitRow,e]
  exact congrArg Matrix.det eq

theorem step_matrix (ht : 2 ≤ t) (hk : t ≤ K) :
    let i : Fin K := ⟨t-1,by omega⟩
    let j : Fin K := ⟨K-t,by omega⟩
    M K t = (M K (t-1)).updateCol j
      ((fun a => M K (t-1) a j) + Pi.single i 1) := by
  intro i j
  ext x y
  by_cases h : y = j
  · subst y
    simp only [Matrix.updateCol_self,Pi.add_apply,Pi.single_apply,M,of_apply]
    by_cases e : x = i
    · have hi : x.val = t-1 := by rw [e]
      have hj : j.val = K-t := rfl
      rw [if_pos e]
      split_ifs <;> first | omega | ring
    · rw [if_neg e,add_zero]
      have hxi : x.val ≠ t-1 := fun h => e (Fin.ext h)
      have hj : j.val = K-t := rfl
      split_ifs <;> first | rfl | omega
  · have hne : y.val ≠ K-t := fun e => h (Fin.ext e)
    rw [Matrix.updateCol_ne h]
    simp only [M,of_apply]
    split_ifs <;> first | rfl | omega

#print axioms initial
#print axioms step_matrix

theorem add_column {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i j : n) (ha : A.det ≠ 0) :
    ∃ x : n → ℝ, A.mulVec x = Pi.single i 1 ∧
      (A.updateCol j ((fun a => A a j) + Pi.single i 1)).det = A.det * (1 + x j) := by
  let u : n → ℝ := Pi.single i 1
  refine ⟨A.det⁻¹ • A.cramer u, ?_, ?_⟩
  · rw [Matrix.mulVec_smul,Matrix.mulVec_cramer,inv_smul_smul₀ ha]
  · have eq : A.updateCol j (fun a => A a j) = A := by
      ext a b
      by_cases e : b = j
      · subst b; simp
      · rw [Matrix.updateCol_ne e]
    rw [Matrix.det_updateCol_add,eq, Pi.smul_apply,smul_eq_mul,Matrix.cramer_apply]
    unfold u
    field_simp

#print axioms add_column
end PartialTrees
