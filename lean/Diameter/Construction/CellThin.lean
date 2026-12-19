import Diameter.Grid.CellEnergy

noncomputable section
namespace RulerGrid
open Finset Real Classical
variable {A B : Finset ℕ} {h k : ℕ} {c p : ℝ}

def thin (A : Finset ℕ) (h : ℕ) := A.filter fun x => ∀ y ∈ A, x < y → x+h ≤ y

lemma thin_sub (A : Finset ℕ) (h : ℕ) : thin A h ⊆ A := filter_subset _ _

lemma thin_spaced (A : Finset ℕ) (h : ℕ) : spaced (thin A h) h :=
  fun _ hx y hy hxy => (mem_filter.mp hx).2 y (thin_sub A h hy) hxy

lemma pairs_mono (hs : B ⊆ A) (d : ℕ) : pairs B d ≤ pairs A d := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [← energy_count,← energy_count,energy,energy]
  have hn (x y : ℕ) : 0 ≤ if x < y then (if y-x=d then (1:ℝ) else 0) else 0 := by
    split_ifs <;> norm_num
  refine (sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => sum_nonneg fun y _ => hn x y)).trans ?_
  exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hs (fun y _ _ => hn x y)

lemma removed (A : Finset ℕ) (h : ℕ) :
    (A.card:ℝ) ≤ (thin A h).card + ∑ d ∈ Ico 1 h, (pairs A d:ℝ) := by
  let S := Ico 1 h
  have ht : ((A \ thin A h).card:ℝ) ≤ ∑ d ∈ S, (pairs A d:ℝ) := by
    simp only [← energy_count,energy]
    rw [sum_comm]
    have hn (x y d : ℕ) : 0 ≤ if x < y then (if y-x=d then (1:ℝ) else 0) else 0 := by
      split_ifs <;> norm_num
    rw [show ((A \ thin A h).card:ℝ) = ∑ _x ∈ A \ thin A h, (1:ℝ) by simp]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show A \ thin A h ⊆ A from sdiff_subset)
      (fun x _ _ => sum_nonneg fun d _ => sum_nonneg fun y _ => hn x y d))
    apply sum_le_sum
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    simp only [thin,mem_filter,hx,true_and] at hx'
    push_neg at hx'
    obtain ⟨y,hy,hxy,hy'⟩ := hx'
    have hd : y-x ∈ S := mem_Ico.mpr (by omega)
    refine le_trans ?_ (single_le_sum (fun d _ => sum_nonneg fun z _ => hn x z d) hd)
    refine le_trans ?_ (single_le_sum (fun z _ => hn x z (y-x)) hy)
    simp [hxy]
  have hh := card_sdiff_add_card_eq_card (thin_sub A h)
  have he : ((A \ thin A h).card:ℝ) + (thin A h).card = A.card := by exact_mod_cast hh
  change _ ≤ _ + ∑ d ∈ S, (pairs A d:ℝ)
  linarith

lemma thin_loss (hp : 0 ≤ p) (hc : 0 ≤ c) {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ d : ℕ, 0 < d → (pairs A d:ℝ) ≤ c*(d:ℝ)^p+D) (h : ℕ) :
    (A.card:ℝ) ≤ (thin A h).card + h*(c*(h:ℝ)^p+D) := by
  apply (removed A h).trans
  apply add_le_add_left
  apply le_trans (b:=∑ _d ∈ Ico 1 h, (c*(h:ℝ)^p+D))
  · apply sum_le_sum
    intro d hd
    obtain ⟨h1,h2⟩ := mem_Ico.mp hd
    exact (hf d h1).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr h2.le) hp) hc) _)
  · rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

lemma thin_cell_spaced (hh : 0 < h) (A : Finset ℕ) (s : ℕ) :
    spaced ((thin A (2*h)).image (cell h s)) 2 := by
  intro i hi j hj hij
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  have hxy : x < y := by
    by_contra! hn
    exact (not_le.mpr hij) (Nat.div_le_div_right (Nat.add_le_add_right hn s))
  have ht := thin_spaced A (2*h) x hx y hy hxy
  unfold cell
  rw [← Nat.add_mul_div_left _ 2 hh]
  exact Nat.div_le_div_right (by omega)

end RulerGrid
#print axioms RulerGrid.thin_loss
#print axioms RulerGrid.thin_cell_spaced
#print axioms RulerGrid.pairs_mono
