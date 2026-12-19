import Diameter.Scaling.SuperProfile

noncomputable section
open Finset
namespace RulerScaling

variable {n d : ℕ} {b : ℕ → ℝ}
local notation "T" => (n+2)
local notation "A" => scaleFactor T b
local notation "a" => letterMass T b

/-- The only allowed successor of 1 is the last letter. -/
lemma first_identity (h : ProfileBound n d b) :
    (A * a 1) * b (n+1) = A^2 * b 1 := by
  have hT : 2 ≤ n+2 := by omega
  have e := tailMass_mul_symm hT h.pos h.strict (i:=1) (by omega) (by omega)
  rw [excess_one hT,tailMass_top hT,show n+2-1=n+1 by omega] at e
  rw [← e,← letterMass_mul_tailMass hT h.pos h.strict (i:=1) (by omega) (by omega)]
  ring

lemma endpoint_peak {V : ℝ} (hn : 1 ≤ n) (h : ProfileBound n d b)
    (hv : 0 < b (n+1)) (hh : ((n:ℝ)+1)*b 1 ≤ b (n+1))
    (hrest : ∀ i, 2 ≤ i → i ≤ n+1 → A * a i ≤ V) :
    A * a 1 ≤ V ∧ A^2 ≤ ((n:ℝ)+1)*V := by
  have hT : 2 ≤ n+2 := by omega
  have h1 : ((n:ℝ)+1)*(A * a 1) ≤ A^2 := by
    apply le_of_mul_le_mul_right _ hv
    rw [mul_assoc,first_identity h]
    calc
      _ = A^2 * (((n:ℝ)+1)*b 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  have h2 : A^2 ≤ A*a 1 + n*V := by
    have hu : Icc 1 (n+2-1) = insert 1 (Icc 2 (n+1)) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    calc
      A^2 = A * ∑ i ∈ Icc 1 (n+2-1), a i := by
        rw [← scaleFactor_eq_sum hT h.pos h.strict,pow_two]
      _ = A*a 1 + ∑ i ∈ Icc 2 (n+1), A*a i := by
        rw [hu,mul_sum,sum_insert (by simp)]
      _ ≤ A*a 1 + ∑ _i ∈ Icc 2 (n+1), V := by
        exact add_le_add le_rfl (sum_le_sum fun i hi =>
          hrest i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
      _ = _ := by simp [Nat.card_Icc,show n+1+1-2=n by omega]
  have ha : A*a 1 ≤ V := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
    linarith
  exact ⟨ha,by linarith⟩

#print axioms endpoint_peak
end RulerScaling
