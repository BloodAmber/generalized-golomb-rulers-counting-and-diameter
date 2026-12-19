import Diameter.Grid.CellProfile
import Diameter.Construction.CellCoin
noncomputable section
namespace RulerGrid
open Finset Real
variable {N h : ℕ}

def crossHits (A B : Finset ℕ) (d : ℕ) :=
  ∑ x ∈ A, if x+d ∈ B then (1:ℝ) else 0

lemma cross_bound {A B : Finset ℕ} (d : ℕ) :
    crossHits (A ∪ B) (A ∪ B) d ≤ crossHits A A d + crossHits A B d +
      (crossHits B A d + crossHits B B d) := by
  unfold crossHits
  have h (P : Finset ℕ) :
      (∑ x ∈ P, if x+d ∈ A ∪ B then (1:ℝ) else 0) ≤
      (∑ x ∈ P, if x+d ∈ A then (1:ℝ) else 0) +
      ∑ x ∈ P, if x+d ∈ B then (1:ℝ) else 0 := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    simp only [mem_union]
    split_ifs <;> norm_num
    tauto
  apply le_trans _ (add_le_add (h A) (h B))
  rw [← sum_union_inter]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun _ _ => by split <;> norm_num

lemma cross_zero (A B : Finset ℕ) :
    crossHits A B 0 = ((A ∩ B).card:ℝ) := by
  unfold crossHits
  simp only [Nat.add_zero,← sum_filter,show A.filter (· ∈ B) = A ∩ B by ext; simp]
  simp

lemma grid_hit (hh : 0 < h) (N x : ℕ) :
    avg (fun σ : Draw N h => if x ∈ sampleGrid σ then (1:ℝ) else 0) ≤ 1/h := by
  haveI : NeZero h := ⟨hh.ne'⟩
  let i := index N (x/h)
  have hmem (σ : Draw N h) (hx : x ∈ sampleGrid σ) : (σ i).val = x%h := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    unfold i lifted
    rw [Nat.mul_add_div hh,Nat.div_eq_of_lt (σ (index N y)).isLt,add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt (σ (index N y)).isLt]
  rw [resample i]
  have hu (σ : Draw N h) :
      avg (fun b => if x ∈ sampleGrid (Function.update σ i b) then (1:ℝ) else 0) ≤ 1/h := by
    unfold avg
    rw [Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (by positivity)
    let j : Fin h := ⟨x%h,Nat.mod_lt _ hh⟩
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · split <;> norm_num
    intro b _ hb
    apply if_neg
    intro hx
    have ht := hmem _ hx
    rw [Function.update_self] at ht
    exact hb (Fin.ext ht)
  conv_rhs => rw [← avg_const (X:=Draw N h) (1/(h:ℝ))]
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum fun σ _ => hu σ) (by positivity)

lemma grid_cross (hh : 0 < h) (N d : ℕ) :
    avg (fun σ : Draw N h => avg (fun τ : Draw N h =>
      crossHits (sampleGrid σ) (sampleGrid τ) d)) ≤ (N:ℝ)/h := by
  haveI : NeZero h := ⟨hh.ne'⟩
  conv_rhs => rw [← avg_const (X:=Draw N h) ((N:ℝ)/h)]
  rw [avg]
  conv_rhs => unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro σ _
  unfold crossHits
  rw [avg_sum _ (fun x (τ : Draw N h) => if x+d ∈ sampleGrid τ then (1:ℝ) else 0)]
  apply (sum_le_sum (s:=sampleGrid σ) fun x _ => grid_hit hh N (x+d)).trans_eq
  rw [sum_const,nsmul_eq_mul,sampleGrid,card_image_of_injective _ (lift_strict σ).injective,
    card_range]
  ring

end RulerGrid
#print axioms RulerGrid.grid_cross
