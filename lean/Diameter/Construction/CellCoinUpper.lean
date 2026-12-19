import Diameter.Construction.CellCoin
noncomputable section
namespace RulerGrid
open Finset Real Classical Filter Topology
variable {p : ℝ} {W : ℕ}

def coinWeights (W : ℕ) (P : Finset ℕ) :=
  (16/(W:ℝ))*avg (fun σ : Bits W => if starts σ = P then (1:ℝ) else 0)

lemma coin_total (W : ℕ) (v : Finset ℕ → ℝ) :
    total W (coinWeights W) v = (16/(W:ℝ))*avg (fun σ : Bits W => v (starts σ)) := by
  unfold total coinWeights avg
  simp only [mul_assoc,div_mul_eq_mul_div,← mul_sum,← sum_div,sum_mul]
  rw [sum_comm]
  congr 3
  apply sum_congr rfl
  intro σ _
  rw [sum_eq_single_of_mem _ (starts_pattern σ)]
  · simp
  intro P _ he
  simp [Ne.symm he]

theorem coin_cost (hp : 0 < p) (hw : 0 < W) : optimum W p 4 ≤ 16/W := by
  apply csInf_le (values_bdd W p 4)
  refine ⟨coinWeights W,⟨?_,?_⟩,?_,?_⟩
  · intro P _
    unfold coinWeights avg
    positivity
  · intro d hd
    rw [coin_total,one_mul]
    apply (mul_le_mul_of_nonneg_left (starts_pairs W hd) (by positivity : 0 ≤ 16/(W:ℝ))).trans
    rw [show (16:ℝ)/W*(W/16) = 1 by field_simp]
    exact one_le_rpow (by exact_mod_cast hd) hp.le
  · rw [mass,coin_total,starts_mass]
    field_simp
    <;> ring
  · rw [cost,coin_total,avg_const,mul_one]

end RulerGrid
#print axioms RulerGrid.coin_cost
