import Diameter.SmallExponent.CellMenu
noncomputable section
namespace RulerGrid
open Real Finset Classical
variable {K W : ℕ}

def Target (K W : ℕ) (w : Finset ℕ → ℝ) :=
  (∀ P ∈ patterns W, 0 ≤ w P) ∧ cost W w = 1 ∧
  (1-3/(K:ℝ))*((W:ℝ)/K) ≤ mass W w ∧
  ∀ d : ℕ, 0 < d → row W w d ≤ (W:ℝ)/(K:ℝ)^2*(1-meanDeficit K ((d:ℝ)/K))

lemma average_menu (hk : 0 < K) (f : ℕ → Finset ℕ → ℝ)
    (hf : ∀ i ∈ range K, Menu K W (i+1) (f i)) : ∃ w, Target K W w := by
  have h0 := hf 0 (mem_range.mpr hk)
  let w := fun P => f 0 P/2+(∑ i ∈ range K, f i P)/(2*K:ℝ)
  have ht (v : Finset ℕ → ℝ) :
      total W w v = total W (f 0) v/2 + (∑ i ∈ range K, total W (f i) v)/(2*K:ℝ) := by
    simp only [total,w,add_mul,div_mul_eq_mul_div,sum_mul,sum_add_distrib,← sum_div]
    rw [sum_comm (s:=patterns W) (t:=range K)]
  refine ⟨w,?_,?_,?_,?_⟩
  · intro P hP
    exact add_nonneg (div_nonneg (h0.1 P hP) (by norm_num))
      (div_nonneg (sum_nonneg fun i hi => (hf i hi).1 P hP) (by positivity))
  · rw [cost,ht]
    change cost W (f 0)/2+(∑ i ∈ range K, cost W (f i))/(2*K:ℝ) = 1
    rw [h0.2.1,sum_congr rfl (fun i hi => (hf i hi).2.1),sum_const,card_range,nsmul_eq_mul]
    field_simp
    <;> ring
  · rw [mass,ht]
    apply le_trans _ (add_le_add (div_le_div_of_nonneg_right h0.2.2.1 (by norm_num : (0:ℝ) ≤ 2))
      (div_le_div_of_nonneg_right (sum_le_sum (s:=range K) fun i hi => (hf i hi).2.2.1)
        (by positivity : (0:ℝ) ≤ 2*K)))
    rw [sum_const,card_range,nsmul_eq_mul]
    apply le_of_eq
    field_simp
    <;> ring
  intro d hd
  rw [row,ht]
  apply (add_le_add (div_le_div_of_nonneg_right (h0.2.2.2 d hd) (by norm_num : (0:ℝ) ≤ 2))
    (div_le_div_of_nonneg_right (sum_le_sum (s:=range K) fun i hi => (hf i hi).2.2.2 d hd)
      (by positivity : (0:ℝ) ≤ 2*K))).trans_eq
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,meanDeficit]
  simp only [zero_add]
  field_simp
  <;> ring

end RulerGrid
#print axioms RulerGrid.average_menu
