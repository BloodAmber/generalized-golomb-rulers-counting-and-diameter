import Diameter.Grid.CellMoment
noncomputable section
namespace RulerGrid
open Finset Real Classical
variable {W T : ℕ} {w : Finset ℕ → ℝ} {p M : ℝ}

lemma square_price (hf : feasible W p 1 w) (T : ℕ) (a b : ℝ) :
    2*a*b*T*mass W w ≤ a^2*total W w (squareMass W T) +
      (W+T:ℝ)*b^2*cost W w := by
  unfold mass cost total
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro P hP
  have hs : P ⊆ range W := mem_powerset.mp (mem_filter.mp hP).1
  let Z (z : ℕ) := ∑ u ∈ range T, hit P u z
  have h1 : ∑ z ∈ range (W+T), Z z = (T:ℝ)*P.card := by
    unfold Z
    rw [sum_comm,sum_congr rfl (fun u hu => hit_sum hs (mem_range.mp hu))]
    simp
  have h2 : ∑ z ∈ range (W+T), (2*a*b)*Z z ≤
      ∑ z ∈ range (W+T), (a^2*(Z z)^2+b^2) := by
    apply sum_le_sum
    intro z _
    nlinarith only [sq_nonneg (a*Z z-b)]
  rw [← mul_sum,h1,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_add] at h2
  change _ ≤ a^2*(w P*∑ z ∈ range (W+T), (Z z)^2) + (W+T:ℝ)*b^2*(w P*1)
  linarith only [mul_le_mul_of_nonneg_left h2 (hf.1 P hP)]

theorem packing (hw : 0 < W) (ht : 0 < T) (hp : 0 < p) (hm : 0 < M) :
    ((T:ℝ)*M)^2/((W+T:ℝ)*(T*(M+T*(T:ℝ)^p))) ≤ optimum W p M := by
  apply le_csInf (show (values W p M).Nonempty from ⟨_,singleton_value hw hm.le p⟩)
  rintro _ ⟨w,hf,he,rfl⟩
  let A := (T:ℝ)*(M+T*(T:ℝ)^p)
  have ha : 0 < A := by unfold A; positivity
  have h1 := square_price hf T (T*M) A
  have h2 := square_bound hf hp T
  rw [he] at h1 h2
  change total W w (squareMass W T) ≤ A at h2
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ha
  change A*((T:ℝ)*M)^2 ≤ A*(cost W w*((W+T:ℝ)*A))
  linarith only [h1,mul_le_mul_of_nonneg_left h2 (sq_nonneg ((T:ℝ)*M))]

end RulerGrid
#print axioms RulerGrid.packing
