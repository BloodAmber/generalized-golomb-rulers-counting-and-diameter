import Diameter.Grid.CellCompare
noncomputable section
namespace RulerGrid
open Finset Real
variable {W : ℕ}

abbrev Bits (W : ℕ) := Fin (W+1) → Bool
def pulse (σ : Bits W) (x : ℕ) : Prop := σ (index W x) = true ∧ σ (index W (x+1)) = false
open Classical
def starts (σ : Bits W) := (range W).filter (pulse σ)
def bit (x y : Bool) : ℝ := if x = true ∧ y = false then 1 else 0
def onBit (x : ℕ) (σ : Bits W) := bit (σ (index W x)) (σ (index W (x+1)))

lemma starts_pattern (σ : Bits W) : starts σ ∈ patterns W := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩
  intro x hx y hy hxy
  have h1 := (mem_filter.mp hx).2.2
  have h2 := (mem_filter.mp hy).2.1
  by_contra! h
  rw [show y = x+1 by omega,h1] at h2
  contradiction

lemma idx_ne {x y : ℕ} (h : x < y) (hy : y ≤ W) : index W x ≠ index W y := by
  intro he
  have := congrArg Fin.val he
  simp only [index] at this
  omega

lemma mean_bit {x : ℕ} (hx : x < W) :
    avg (onBit x : Bits W → ℝ) = 1/4 := by
  unfold onBit
  rw [pair_avg _ _ (idx_ne (Nat.lt_succ_self x) hx)]
  simp only [avg, Fintype.sum_bool, bit]
  norm_num

lemma mean_product {x y : ℕ} (hx : x+1 < y) (hy : y < W) :
    avg (fun σ : Bits W => onBit x σ * onBit y σ) = 1/16 := by
  have aux (i : ℕ) (hi : i < y) (σ : Bits W) (b : Bool) :
      onBit y (Function.update σ (index W i) b) = onBit y σ := by
    unfold onBit
    rw [Function.update_of_ne (idx_ne hi hy.le).symm,
      Function.update_of_ne (idx_ne (show i < y+1 by omega) hy).symm]
  have h := factor_pair (index W x) (index W (x+1)) (idx_ne (by omega) (by omega))
    bit (onBit y) (aux x (by omega)) (aux (x+1) hx)
  rw [mean_bit hy] at h
  convert h using 1
  simp only [avg, Fintype.sum_bool, bit]
  norm_num

lemma starts_mass (W : ℕ) :
    avg (fun σ : Bits W => ((starts σ).card:ℝ)) = W/4 := by
  have he (σ : Bits W) : ((starts σ).card:ℝ) = ∑ x ∈ range W, onBit x σ := by
    rw [show ((starts σ).card:ℝ) = ∑ _x ∈ starts σ, (1:ℝ) by simp,starts,sum_filter]
    apply sum_congr rfl
    intro x _
    unfold pulse onBit bit
    split_ifs <;> rfl
  simp_rw [he]
  rw [avg_sum _ (fun x => (onBit x : Bits W → ℝ))]
  rw [sum_congr rfl (fun x hx => mean_bit (mem_range.mp hx))]
  simp; ring

end RulerGrid
#print axioms RulerGrid.starts_mass
#print axioms RulerGrid.mean_product
