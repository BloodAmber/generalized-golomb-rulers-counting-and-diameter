import Counting.LowerBounds.BlendCollision

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

def penalty (k r i : ℕ) := log (k+r:ℕ) - log (base k r i)
def overhead (k r : ℕ) := ((k+r:ℕ):ℝ)*((k+r:ℕ)+1)/4 + 114*(r:ℝ)^2

lemma penalty_bound (h : Size k r) :
    ∑ i ∈ letters k r, (i:ℝ)*penalty k r i ≤ overhead k r := by
  have hr := h.pos
  have hk := h.large
  let J := Ioc (k-6*r) (k+2*r)
  let f := fun i : ℕ => (i:ℝ)*(log (k+r:ℕ) - log i)
  have hf (i) (hi : i ∈ Icc 1 (k+r)) : 0 ≤ f i :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (log_le_log
      (Nat.cast_pos.mpr (mem_Icc.mp hi).1) (Nat.cast_le.mpr (mem_Icc.mp hi).2)))
  apply le_trans (b:=∑ i ∈ letters k r,
    ((if i ∈ Icc 1 (k+r) then f i else 0) + (if i ∈ J then 14*(r:ℝ) else 0)))
  · refine sum_le_sum fun i hi => ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    by_cases ht : i ≤ k-6*r
    · have ha : i ∈ Icc 1 (k+r) := mem_Icc.mpr ⟨by omega,by omega⟩
      have hn : i ∉ J := fun he => (not_lt_of_ge ht) (mem_Ioc.mp he).1
      simp [penalty,base,min_eq_left ht,ha,hn,f]
    have hj : i ∈ J := mem_Ioc.mpr ⟨by omega,hu⟩
    rw [if_pos hj,penalty,base,min_eq_right (le_of_not_ge ht)]
    apply le_add_of_nonneg_of_le (by split; exact hf i ‹_›; exact le_rfl)
    have hb : 0 < ((k-6*r:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    have hp : 0 < ((k+r:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    have hv := log_le_sub_one_of_pos (div_pos hp hb)
    rw [log_div hp.ne' hb.ne'] at hv
    apply le_trans (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg i))
    rw [show ((k+r:ℕ):ℝ)/((k-6*r:ℕ):ℝ)-1 = (((k+r:ℕ):ℝ)-((k-6*r:ℕ):ℝ))/((k-6*r:ℕ):ℝ) by
      rw [sub_div,div_self hb.ne'],← mul_div_assoc,div_le_iff₀ hb]
    have h1 : (i:ℝ) ≤ 2*((k-6*r:ℕ):ℝ) := by
      exact_mod_cast (show i ≤ 2*(k-6*r) by omega)
    have h2 : ((k+r:ℕ):ℝ) = ((k-6*r:ℕ):ℝ)+7*r := by exact_mod_cast (show k+r=k-6*r+7*r by omega)
    nlinarith [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) r)]
  rw [sum_add_distrib,← sum_filter,← sum_filter]
  apply add_le_add
  · exact (sum_le_sum_of_subset_of_nonneg (fun _ hi => (mem_filter.mp hi).2)
      (fun i hi _ => hf i hi)).trans (log_loss (k+r))
  · rw [sum_const,nsmul_eq_mul]
    have hj : J.card = 8*r := by unfold J; rw [Nat.card_Ioc]; omega
    have hc : (((letters k r).filter fun i => i ∈ J).card:ℝ) ≤ 8*r := by
      exact_mod_cast (card_le_card (show (letters k r).filter (fun i => i ∈ J) ⊆ J from
        fun _ hi => (mem_filter.mp hi).2)).trans_eq hj
    nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) r)]

lemma path_bound (h : Size k r) (g : List ℕ) (hg : ∀ i ∈ g, i ∈ letters k r)
    (hc : ∀ i, g.count i ≤ i) :
    (g.map (penalty k r)).sum ≤ overhead k r := by
  rw [by_count g hg]
  apply le_trans _ (penalty_bound h)
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hc i)) ?_
  obtain ⟨hp,hu⟩ := base_bounds h hi
  exact sub_nonneg.mpr (log_le_log hp (hu.trans (Nat.cast_le.mpr (Nat.le_add_right k r))))

end RulerInterval.Blend
#print axioms RulerInterval.Blend.path_bound
