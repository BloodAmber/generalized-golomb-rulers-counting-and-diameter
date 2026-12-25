import Counting.Complements.MaskSplit

namespace Orientation
open Matrix Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def chosen (t : V → Bool) := univ.filter (fun i => t i = true)

def cuts (s : V → Bool) (r : V) :=
  univ.filter (fun t : V → Bool => t r = false ∧ (chosen t).card = (chosen s).card)

lemma cuts_card (s : V → Bool) (r : V) :
    (cuts s r).card ≤ (Fintype.card V - 1).choose (chosen s).card := by
  have hi : Function.Injective (chosen (V:=V)) := by
    intro a b h
    funext i
    have hi : i ∈ chosen a ↔ i ∈ chosen b := by rw [h]
    simp [chosen] at hi
    exact hi
  rw [← card_image_of_injective _ hi]
  have h : (cuts s r).image chosen ⊆ powersetCard (chosen s).card (univ.erase r) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,h2⟩ := (mem_filter.mp ht).2
    refine mem_powersetCard.mpr ⟨?_,h2⟩
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    simp [chosen,h1] at hj
  simpa [card_powersetCard,card_erase_of_mem] using card_le_card h

lemma support_cut {s : V → Bool} {r : V} (hr : s r = false) (t : V → Bool)
    (M : Matrix V V ℝ) (hm : ∀ j, j ≠ r → M r j = 0)
    (h : (mask s t M).det ≠ 0) : t ∈ cuts s r := by
  rw [det_apply] at h
  obtain ⟨σ,_,hσ⟩ := exists_ne_zero_of_sum_ne_zero h
  have hz (j : V) : mask s t M (σ j) j ≠ 0 := by
    intro he
    have he' := prod_eq_zero (mem_univ j) (f:=fun i => mask s t M (σ i) i) he
    simp [he'] at hσ
  have ht (j : V) : s (σ j) = t j := by
    by_contra hh
    exact hz j (by simp [mask,hh])
  have hfix : σ.symm r = r := by
    by_contra hh
    exact hz (σ.symm r) (by simp [mask,hm _ hh])
  have hf : σ r = r := by simpa using (congrArg σ hfix).symm
  refine mem_filter.mpr ⟨mem_univ _,by rw [← ht,hf,hr],?_⟩
  rw [← card_image_of_injective _ σ.injective]
  congr 1
  ext i
  simp [chosen,← ht]
  exact ⟨by rintro ⟨a,ha,rfl⟩; exact ha, fun hi => ⟨σ.symm i,by simp [hi]⟩⟩

end
end Orientation
#print axioms Orientation.cuts_card
#print axioms Orientation.support_cut
