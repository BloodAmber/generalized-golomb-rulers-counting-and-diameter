import Diameter.Construction.CellSandwich

noncomputable section
namespace RulerGrid
open Finset Real Classical
variable {W : ℕ} {M p : ℝ}

theorem singleton_value (hw : 0 < W) (hm : 0 ≤ M) (p : ℝ) : M ∈ values W p M := by
  let w := fun P : Finset ℕ => if P = {0} then M else 0
  have hs : ({0} : Finset ℕ) ∈ patterns W := by
    rw [patterns,mem_filter,mem_powerset]
    exact ⟨singleton_subset_iff.mpr (mem_range.mpr hw),by simp [spaced]⟩
  have ht (v : Finset ℕ → ℝ) : total W w v = M*v {0} := by
    simp [total,w,ite_mul,hs]
  refine ⟨w,⟨fun P _ => by unfold w; split <;> simp [hm],?_⟩,?_,?_⟩
  · intro k hk
    have he : pairs {0} k = 0 := beyond
      (singleton_subset_iff.mpr (mem_range.mpr (by decide : 0 < 1))) hk
    rw [ht,he,Nat.cast_zero,mul_zero]
    positivity
  · simp [mass,ht]
  · simp [cost,ht]

theorem optimum_bounds (hw : 0 < W) (hm : 0 < M) (p : ℝ) :
    M/W ≤ optimum W p M ∧ optimum W p M ≤ M := by
  have h := singleton_value hw hm.le p
  refine ⟨le_csInf ⟨M,h⟩ ?_,csInf_le (values_bdd W p M) h⟩
  rintro _ ⟨w,hf,rfl,rfl⟩
  rw [div_le_iff₀ (by positivity),mass,cost,total,total,sum_mul]
  apply sum_le_sum
  intro P hP
  rw [mul_one]
  apply mul_le_mul_of_nonneg_left _ (hf.1 P hP)
  have hs := card_le_card (mem_powerset.mp (mem_filter.mp hP).1)
  rw [card_range] at hs
  exact Nat.cast_le.mpr hs

end RulerGrid
#print axioms RulerGrid.optimum_bounds
