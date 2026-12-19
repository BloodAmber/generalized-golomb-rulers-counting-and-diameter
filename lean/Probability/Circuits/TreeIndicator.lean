import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

noncomputable section
open Classical Finset Matrix
namespace TreeIndicator

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The matrix with row `i` equal to `e_i - (if i = r then 0 else e_(f i))`. -/
def treeMatrix (r : V) (f : V → V) : Matrix V V ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) - (if i = r then 0 else if f i = j then 1 else 0)

omit [Fintype V] in
lemma treeMatrix_apply (r : V) (f : V → V) (i j : V) :
    treeMatrix r f i j =
      (if i = j then (1 : ℝ) else 0) - (if i = r then 0 else if f i = j then 1 else 0) :=
  rfl

omit [Fintype V] in
lemma treeMatrix_row (r : V) (f : V → V) (i : V) :
    treeMatrix r f i = Pi.single i (1 : ℝ) - (if i = r then 0 else Pi.single (f i) (1 : ℝ)) := by
  funext j
  simp only [treeMatrix_apply, Pi.sub_apply]
  by_cases hir : i = r
  · simp [hir, Pi.single_apply, eq_comm]
  · simp only [hir, ↓reduceIte, Pi.single_apply]
    by_cases hij : i = j <;> by_cases hfj : f i = j
    · subst hij; simp [hfj]
    · subst hij; simp [hfj, Ne.symm hfj]
    · subst hfj; simp [hij, Ne.symm hij]
    · simp [hij, Ne.symm hij, hfj, Ne.symm hfj]

/-- If `M *ᵥ v = 0` for a nonzero vector `v`, then `M.det = 0`. -/
private lemma det_eq_zero_of_mulVec_eq_zero {M : Matrix V V ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (hMv : ∀ i, ∑ j, M i j * v j = 0) : M.det = 0 := by
  have hk : ∃ k, v k ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (funext h)
  obtain ⟨k, hvk⟩ := hk
  let F := (Matrix.detRowAlternating : (V → ℝ) [⋀^V]→ₗ[ℝ] ℝ)
  have hcol : v k • Mᵀ k = - ∑ j ∈ univ.erase k, v j • Mᵀ j := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Finset.sum_apply, transpose_apply]
    have hi := hMv i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hi
    simp_rw [mul_comm (v _) (M i _)]
    linarith
  have hdet : v k * M.det = 0 := by
    rw [← Matrix.det_transpose]
    change v k * F Mᵀ = 0
    have h1 : v k * F Mᵀ = F (Function.update Mᵀ k (v k • Mᵀ k)) := by
      rw [F.map_update_smul, Function.update_eq_self, smul_eq_mul]
    rw [h1, hcol, F.map_update_neg, F.map_update_sum]
    rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    rw [F.map_update_smul, smul_eq_mul]
    have hzero : F (Function.update Mᵀ k (Mᵀ j)) = 0 :=
      F.map_eq_zero_of_eq (Function.update Mᵀ k (Mᵀ j)) (by simp [hjk]) hjk.symm
    rw [hzero, mul_zero]
  exact (mul_eq_zero.mp hdet).resolve_left hvk

/-- The determinant of `treeMatrix r f` is `1` if every vertex reaches `r` under iterates of `f`,
and `0` otherwise. -/
theorem det_treeMatrix (r : V) (f : V → V) (_hr : f r = r) :
    (treeMatrix r f).det = if (∀ i, ∃ n : ℕ, f^[n] i = r) then 1 else 0 := by
  split_ifs with hall
  · -- Success case: every vertex reaches `r`; only the identity permutation contributes to `det`.
    let depth : V → ℕ := fun i => Nat.find (hall i)
    have hdepth_lt : ∀ i, i ≠ r → depth (f i) < depth i := by
      intro i hir
      have hspec : f^[depth i] i = r := Nat.find_spec (hall i)
      cases hd : depth i with
      | zero =>
        rw [hd] at hspec
        exact absurd hspec hir
      | succ k =>
        rw [hd, Function.iterate_succ_apply] at hspec
        have hle : depth (f i) ≤ k := Nat.find_min' (hall (f i)) hspec
        omega
    have hdiag : ∀ i, treeMatrix r f i i = 1 := by
      intro i
      simp only [treeMatrix_apply, ↓reduceIte]
      split_ifs with h1 h2
      · ring
      · exfalso
        have hlt := hdepth_lt i h1
        rw [h2] at hlt
        exact lt_irrefl _ hlt
      · ring
    have hoff : ∀ i j, i ≠ j → treeMatrix r f i j ≠ 0 → depth j < depth i := by
      intro i j hij hne
      simp only [treeMatrix_apply, if_neg hij] at hne
      split_ifs at hne with h1 h2
      · norm_num at hne
      · exact h2 ▸ hdepth_lt i h1
      · norm_num at hne
    rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm V)]
    · simp [hdiag]
    · intro σ _ hσ
      have hprod : ∏ i : V, treeMatrix r f (σ i) i = 0 := by
        by_contra hne
        have hterm : ∀ i : V, treeMatrix r f (σ i) i ≠ 0 := by
          intro i hi
          exact hne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
        have hle : ∀ i ∈ (Finset.univ : Finset V), depth i ≤ depth (σ i) := by
          intro i _
          by_cases hsi : σ i = i
          · rw [hsi]
          · exact le_of_lt (hoff (σ i) i hsi (hterm i))
        have hsum : ∑ i : V, depth i = ∑ i : V, depth (σ i) :=
          (Equiv.sum_comp σ depth).symm
        have heq : ∀ i ∈ (Finset.univ : Finset V), depth i = depth (σ i) :=
          (Finset.sum_eq_sum_iff_of_le hle).mp hsum
        have hex : ∃ i, σ i ≠ i := by
          by_contra h
          push_neg at h
          exact hσ (Equiv.ext h)
        obtain ⟨i, hi⟩ := hex
        have hlt : depth i < depth (σ i) := hoff (σ i) i hi (hterm i)
        have heqi : depth i = depth (σ i) := heq i (Finset.mem_univ i)
        omega
      simp [hprod]
    · intro h; exact absurd (Finset.mem_univ 1) h
  · -- Failure case: indicator of vertices that never reach `r` is a nonzero kernel vector.
    let B : V → Prop := fun i => ¬ ∃ n : ℕ, f^[n] i = r
    let v : V → ℝ := fun i => if B i then 1 else 0
    have hv : v ≠ 0 := by
      push_neg at hall
      obtain ⟨i, hi⟩ := hall
      intro h0
      have hvi := congrFun h0 i
      simp [v, B, hi] at hvi
    apply det_eq_zero_of_mulVec_eq_zero hv
    intro i
    have hsum : ∑ j : V, treeMatrix r f i j * v j =
        v i - (if i = r then 0 else v (f i)) := by
      simp only [treeMatrix_apply, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · simp
      · split_ifs with hir
        · simp
        · simp
    rw [hsum]
    by_cases hir : i = r
    · subst hir
      have hrB : ¬ B i := fun h => h ⟨0, rfl⟩
      simp [v, hrB]
    · rw [if_neg hir]
      have hiff : B i ↔ B (f i) := by
        simp only [B, not_iff_not]
        constructor
        · rintro ⟨n, hn⟩
          cases n with
          | zero => exact absurd hn hir
          | succ k =>
            rw [Function.iterate_succ_apply] at hn
            exact ⟨k, hn⟩
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
      simp [v, hiff]

#print axioms det_treeMatrix

end TreeIndicator
