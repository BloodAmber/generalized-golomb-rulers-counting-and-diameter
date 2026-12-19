import Diameter.Construction.CellCoin
noncomputable section
namespace RulerGrid
open Finset Real
variable {P : Finset ℕ} {W T u v : ℕ}

def hit (P : Finset ℕ) (u z : ℕ) : ℝ :=
  if z ∈ P.image (·+u) then 1 else 0

lemma shifted_sum (hs : P ⊆ range W) (hu : u < T) (F : ℕ → ℝ) :
    ∑ z ∈ range (W+T), hit P u z * F z = ∑ x ∈ P, F (x+u) := by
  have hi : Function.Injective (·+u : ℕ → ℕ) := fun _ _ h => Nat.add_right_cancel h
  have hsub : P.image (·+u) ⊆ range (W+T) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.add_lt_add (mem_range.mp (hs hx)) hu)
  rw [← sum_image hi.injOn]
  simp only [hit,ite_mul,one_mul,zero_mul,← sum_filter]
  rw [show (range (W+T)).filter (· ∈ P.image (·+u)) = P.image (·+u) by
    ext x; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h => hsub h]

lemma shifted_pairs (hs : P ⊆ range W) (hu : u < T) (hv : v < u) :
    ∑ z ∈ range (W+T), hit P u z * hit P v z = (pairs P (u-v):ℝ) := by
  rw [shifted_sum hs hu,pairs_step P (Nat.sub_pos_of_lt hv)]
  apply sum_congr rfl
  intro x _
  have he : x+u ∈ P.image (·+v) ↔ x+(u-v) ∈ P := by
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      rwa [show x+(u-v) = y by omega]
    exact fun h => mem_image.mpr ⟨_,h,by omega⟩
  simp [hit,he]

end RulerGrid
#print axioms RulerGrid.shifted_pairs
