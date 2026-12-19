import Diameter.Scaling.LongStep
open Adjacency Finset
namespace RulerScaling
noncomputable section

lemma inventory_sum (m : ℕ → ℕ) (w : ℕ → ℝ) :
    ∀ k : ℕ, ((inventoryList m k).map w).sum = ∑ i ∈ Icc 1 k, (m i:ℝ)*w i
  | 0 => by simp [inventoryList]
  | k+1 => by
    simp only [inventoryList,List.map_append,List.sum_append,List.map_replicate,
      List.sum_replicate,nsmul_eq_mul]
    rw [inventory_sum m w k]
    have eq : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
      ext x
      simp only [mem_Icc,mem_insert]
      omega
    rw [eq,sum_insert (by simp),add_comm]

theorem long_budget {k : ℕ} {m : ℕ → ℕ}
    (r : Regular (k+1) (fun i => (m i:ℝ))) {g : List ℕ}
    (hg : g.Perm (inventoryList m k)) (V : ℝ) :
    let b := fun i => (m i:ℝ)
    let A := scaleFactor (k+1) b
    (g.map (fun i => 2*(V/A)/tailMass (k+1) b i)).sum = 2*V := by
  intro b A
  have hA : 0 < A := scaleFactor_pos r.size r.pos r.strict
  have h := sum_inventory_div_tailMass r.size r.pos r.strict
  rw [Nat.add_sub_cancel] at h
  rw [(hg.map _).sum_eq,inventory_sum]
  calc
    _ = 2*(V/A) * ∑ i ∈ Icc 1 k, b i / tailMass (k+1) b i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold b
      ring
    _ = 2*V := by
      change (∑ i ∈ Icc 1 k, b i / tailMass (k+1) b i) = A at h
      rw [h,mul_assoc,div_mul_cancel₀ _ hA.ne']

end
end RulerScaling
#print axioms RulerScaling.long_budget
