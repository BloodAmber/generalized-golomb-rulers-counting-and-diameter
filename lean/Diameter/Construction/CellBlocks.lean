import Diameter.Construction.CellThin

noncomputable section
namespace RulerGrid
open Finset
variable {A : Finset ℕ} {W m h : ℕ}

def piece (A : Finset ℕ) (W b : ℕ) := A.filter fun x => b*W ≤ x ∧ x < (b+1)*W
def block (A : Finset ℕ) (W b : ℕ) := (piece A W b).image fun x => x-b*W

lemma block_sub (A : Finset ℕ) (W b : ℕ) : block A W b ⊆ range W := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hy
  rw [add_mul,one_mul] at h2
  exact mem_range.mpr (by omega)

lemma block_spaced (ha : spaced A h) (W b : ℕ) : spaced (block A W b) h := by
  intro x hx y hy hxy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨hi,hi',_⟩ := mem_filter.mp hi
  obtain ⟨hj,hj',_⟩ := mem_filter.mp hj
  have := ha i hi j hj (by omega)
  omega

lemma shift_inj (A : Finset ℕ) (W b : ℕ) :
    Set.InjOn (fun x => x-b*W) (piece A W b) := by
  intro x hx y hy he
  have h1 := (mem_filter.mp hx).2.1
  have h2 := (mem_filter.mp hy).2.1
  dsimp at he
  omega

lemma block_energy (A : Finset ℕ) (W b : ℕ) (u : ℕ → ℝ) :
    energy (block A W b) u = energy (piece A W b) u := by
  rw [energy,block,sum_image (shift_inj A W b),energy]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_image (shift_inj A W b)]
  refine sum_congr rfl fun y hy => ?_
  have h1 := (mem_filter.mp hx).2.1
  have h2 := (mem_filter.mp hy).2.1
  simp only [show x-b*W < y-b*W ↔ x < y by omega,show y-b*W-(x-b*W) = y-x by omega]

lemma piece_eq (A : Finset ℕ) (hW : 0 < W) (b : ℕ) :
    piece A W b = A.filter fun x => x/W=b := by
  ext x
  simp only [piece,mem_filter]
  rw [← Nat.le_div_iff_mul_le hW,← Nat.div_lt_iff_lt_mul hW]
  exact and_congr_right fun _ => by omega

lemma block_total (ha : A ⊆ range (m*W)) (hW : 0 < W) :
    ∑ b ∈ range m, (block A W b).card = A.card := by
  have hx : ∀ x ∈ A, x/W ∈ range m := fun x hx =>
    mem_range.mpr ((Nat.div_lt_iff_lt_mul hW).mpr (mem_range.mp (ha hx)))
  rw [card_eq_sum_card_fiberwise hx]
  refine sum_congr rfl fun b _ => ?_
  rw [block,card_image_iff.mpr (shift_inj A W b),piece_eq A hW]

lemma block_pairs (ha : A ⊆ range (m*W)) (hW : 0 < W) (d : ℕ) :
    ∑ b ∈ range m, (pairs (block A W b) d:ℝ) ≤ (pairs A d:ℝ) := by
  have hx : ∀ x ∈ A, x/W ∈ range m := fun x hx =>
    mem_range.mpr ((Nat.div_lt_iff_lt_mul hW).mpr (mem_range.mp (ha hx)))
  simp_rw [← energy_count,block_energy,energy]
  conv_rhs => rw [← sum_fiberwise_of_maps_to hx]
  apply sum_le_sum
  intro b _
  rw [piece_eq A hW]
  apply sum_le_sum
  intro x _
  apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
  intro y _ _
  split_ifs <;> norm_num

end RulerGrid
#print axioms RulerGrid.block_total
#print axioms RulerGrid.block_pairs
#print axioms RulerGrid.block_spaced
