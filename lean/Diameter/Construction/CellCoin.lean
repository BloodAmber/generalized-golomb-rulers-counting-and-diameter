import Diameter.Construction.CellBits
noncomputable section
namespace RulerGrid
open Finset Real Classical
variable {W d : ℕ}

lemma pairs_step (P : Finset ℕ) (hd : 0 < d) :
    (pairs P d:ℝ) = ∑ x ∈ P, if x+d ∈ P then (1:ℝ) else 0 := by
  rw [← energy_count,energy]
  apply sum_congr rfl
  intro x _
  by_cases h : x+d ∈ P
  · rw [if_pos h,sum_eq_single_of_mem _ h]
    · simp [hd]
    intro y _ hy
    split_ifs <;> first | rfl | omega
  rw [if_neg h]
  apply sum_eq_zero
  intro y hy
  have : y ≠ x+d := by rintro rfl; contradiction
  split_ifs <;> first | rfl | omega

lemma starts_pairs (W : ℕ) (hd : 0 < d) :
    avg (fun σ : Bits W => (pairs (starts σ) d:ℝ)) ≤ W/16 := by
  by_cases hd' : d < 2
  · have h (σ : Bits W) := separated_vanish (mem_filter.mp (starts_pattern σ)).2 hd'
    simp only [h,Nat.cast_zero,avg_const]
    positivity
  let F (x : ℕ) (σ : Bits W) := if x+d < W then onBit x σ*onBit (x+d) σ else 0
  have he (σ : Bits W) : (pairs (starts σ) d:ℝ) = ∑ x ∈ range W, F x σ := by
    rw [pairs_step _ hd,starts,sum_filter]
    apply sum_congr rfl
    intro x _
    simp only [mem_filter,mem_range,F,pulse,onBit,bit]
    split_ifs <;> norm_num <;> tauto
  simp_rw [he]
  rw [avg_sum _ F]
  apply le_trans (b:=∑ _x ∈ range W, (1:ℝ)/16)
  · apply sum_le_sum
    intro x _
    by_cases h : x+d < W
    · simp only [F,h,if_true]
      exact (mean_product (by omega : x+1 < x+d) h).le
    simp [F,h,avg_const]
  simp; linarith

end RulerGrid
#print axioms RulerGrid.starts_pairs
