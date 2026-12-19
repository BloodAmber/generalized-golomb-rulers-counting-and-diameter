import Counting.LowerBounds.BlendShort

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

local notation "D" => letters k r

def layerMass (b r i : ℕ) : ℝ := if i ≤ b then (degree b (6*r) i:ℝ) else 0

lemma layer_sum {b : ℕ} (hb : b ≤ k+2*r) :
    (b:ℝ)^2/2 - 72*(r:ℝ)^2 ≤ ∑ i ∈ D, layerMass b r i := by
  let L := (Icc 1 b).filter (fun i => i < 6*r ∨ b+1-6*r < i)
  have hs : L ⊆ Icc 1 (6*r) ∪ Ioc (b+1-6*r) b := by
    intro i hi
    simp only [L,mem_filter,mem_Icc,mem_union,mem_Ioc] at hi ⊢
    omega
  have hl : L.card ≤ 12*r := by
    apply ((card_le_card hs).trans (card_union_le _ _)).trans
    rw [Nat.card_Icc,Nat.card_Ioc]; omega
  have ht (i) (hi : i ∈ Icc 1 b) :
      (i:ℝ) ≤ (if i ∈ D then layerMass b r i else 0) + (if i ∈ L then (6:ℝ)*r else 0) := by
    have he := (mem_Icc.mp hi).2
    have hj : i ≤ degree b (6*r) i + 6*r := by unfold degree; omega
    have hu : (i:ℝ) ≤ degree b (6*r) i + 6*(r:ℝ) := by exact_mod_cast hj
    by_cases hh : i ∈ D
    · rw [if_pos hh,layerMass,if_pos he]
      split
      · exact hu
      rename_i hh'
      have hx : i ≤ b+1-6*r := le_of_not_gt fun e => hh' (mem_filter.mpr ⟨hi,Or.inr e⟩)
      simp [degree,min_eq_left hx]
    have hx : i < 6*r := by simp only [letters,mem_Icc] at hh; omega
    rw [if_neg hh,if_pos (show i ∈ L from mem_filter.mpr ⟨hi,Or.inl hx⟩),zero_add]
    exact_mod_cast hx.le
  have hv := sum_le_sum ht
  rw [linear_sum,sum_add_distrib,← sum_filter,← sum_filter,sum_const,nsmul_eq_mul] at hv
  have hc : (((Icc 1 b).filter fun i => i ∈ L).card:ℝ) ≤ 12*r := by
    exact_mod_cast (card_le_card (show (Icc 1 b).filter (fun i => i ∈ L) ⊆ L from
      fun _ hi => (mem_filter.mp hi).2)).trans hl
  have hw : ∑ i ∈ (Icc 1 b).filter (fun i => i ∈ D), layerMass b r i ≤
      ∑ i ∈ D, layerMass b r i := by
    apply sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2)
    intro i _ _
    unfold layerMass; split <;> positivity
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) r),Nat.cast_nonneg (α:=ℝ) b]

lemma mass_sum (k r : ℕ) :
    ((k+r:ℕ):ℝ)^2/2 - 72*(r:ℝ)^2 ≤ ∑ i ∈ letters k r, mass k r i := by
  have he (i) : mass k r i = (layerMass k r i + layerMass (k+2*r) r i)/2 := mass_formula k r i
  simp only [he,← sum_div,sum_add_distrib]
  have ha := layer_sum (Nat.le_add_right k (2*r)) (k:=k) (r:=r)
  have hb := layer_sum (le_refl (k+2*r)) (k:=k) (r:=r)
  push_cast at hb ⊢
  nlinarith [sq_nonneg (r:ℝ)]

def moment (b : ℕ) : ℝ := (b:ℝ)*(b+1)*(2*b+1)/6

lemma layer_cost (h : Size k r) (b : ℕ) :
    ∑ i ∈ D, layerMass b r i * i ≤ moment b := by
  simp only [layerMass,ite_mul,zero_mul]
  rw [← sum_filter,moment,← square_sum]
  have hs : (D).filter (fun i => i ≤ b) ⊆ Icc 1 b := by
    intro i hi
    have := h.pos
    simp only [letters,mem_filter,mem_Icc] at hi ⊢
    omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => sq_nonneg (i:ℝ)))
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (Nat.cast_nonneg _)

lemma cost (h : Size k r) {c : ℝ} (hc : 0 ≤ c) {g : List ℕ}
    (hg : ∀ i ∈ g, i ∈ D) (hw : Within k r c g) :
    (g.sum:ℝ) ≤ c*((moment k + moment (k+2*r))/2) := by
  have ht := budget hg hw (fun i => (i:ℝ)) (fun _ _ => Nat.cast_nonneg _)
  rw [show (g.map (fun i : ℕ => (i:ℝ))).sum = (g.sum:ℝ) by simp] at ht
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ hc
  have he (i) : mass k r i = (layerMass k r i + layerMass (k+2*r) r i)/2 := mass_formula k r i
  simp only [he,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
  linarith [layer_cost h k,layer_cost h (k+2*r)]

end RulerInterval.Blend
#print axioms RulerInterval.Blend.mass_sum
#print axioms RulerInterval.Blend.cost
