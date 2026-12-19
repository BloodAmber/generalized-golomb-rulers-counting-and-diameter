import Diameter.Construction.CellBlocks

noncomputable section
namespace RulerGrid
open Finset Real
variable {h k W m : ℕ} {A : Finset ℕ} {p c : ℝ}

def snapped (A : Finset ℕ) (h s : ℕ) := (thin A (2*h)).image (cell h s)

lemma snapped_card (hh : 0 < h) (A : Finset ℕ) (s : ℕ) :
    (snapped A h s).card = (thin A (2*h)).card := by
  have ht : spaced (thin A (2*h)) h :=
    fun x hx y hy hxy => by have := thin_spaced A (2*h) x hx y hy hxy; omega
  have hs : StrictMonoOn (cell h s) (thin A (2*h)) :=
    fun _ hx _ hy hxy => strict_cell hh ht s hx hy hxy
  exact card_image_iff.mpr hs.injOn

lemma snapped_sub (hh : 0 < h) (ha : ∀ x ∈ A, x+h ≤ m*W*h)
    {s : ℕ} (hs : s ∈ range h) : snapped A h s ⊆ range (m*W) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hh).mpr
    ((Nat.add_lt_add_left (mem_range.mp hs) x).trans_le (ha x (thin_sub _ _ hx))))

lemma separated_vanish (ha : spaced A h) (hk : k < h) : pairs A k = 0 := by
  apply Nat.cast_injective (R:=ℝ)
  rw [← energy_count,energy,Nat.cast_zero]
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  by_cases hxy : x < y
  · have := ha x hx y hy hxy
    simp [hxy,show y-x ≠ k by omega]
  · simp [hxy]

lemma kernel_zero (hh : 0 < h) (hk : 2 ≤ k) {d : ℕ} (hd : d < h) :
    kernel h d k = 0 := by
  apply sum_eq_zero
  intro s hs
  have h2 : (d+s)/h < 2 := (Nat.div_lt_iff_lt_mul hh).mpr (by
    have := mem_range.mp hs
    omega)
  exact if_neg (by omega)

theorem transfer (hh : 0 < h) (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 0 ≤ c)
    (hf : ∀ d ≥ h, (pairs A d:ℝ) ≤ c*(d:ℝ)^p) (k : ℕ) :
    ∑ s ∈ range h, (pairs (snapped A h s) k:ℝ) ≤ c*h^2*((h:ℝ)*k)^p := by
  by_cases hk : k < 2
  · rw [sum_eq_zero (fun s _ => by
      rw [show pairs (snapped A h s) k = 0 from
        separated_vanish (thin_cell_spaced hh A s) hk,Nat.cast_zero])]
    positivity
  have ht : spaced (thin A (2*h)) h :=
    fun x hx y hy hxy => by have := thin_spaced A (2*h) x hx y hy hxy; omega
  let S := range (A.sup id + 1)
  have hs : ∀ x ∈ thin A (2*h), ∀ y ∈ thin A (2*h), x < y → y-x ∈ S := by
    intro x _ y hy _
    have hy' : y ≤ A.sup id := le_sup (f:=id) (thin_sub _ _ hy)
    exact mem_range.mpr (by omega)
  unfold snapped
  rw [coarsened_count hh ht,regroup _ _ S hs,mul_assoc c]
  apply le_trans _ (mul_le_mul_of_nonneg_left (coarsen_bound hh (by omega : 1 ≤ k) hp hp' S) hc)
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  by_cases hd : d < h
  · simp [kernel_zero hh (by omega : 2 ≤ k) hd]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (pairs_mono (thin_sub _ _) _)).trans (hf d (by omega)))
    (kernel_nn _ _ _)

end RulerGrid
#print axioms RulerGrid.transfer
#print axioms RulerGrid.snapped_card
#print axioms RulerGrid.snapped_sub
