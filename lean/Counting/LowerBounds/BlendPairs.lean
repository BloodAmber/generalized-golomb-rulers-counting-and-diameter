import Counting.LowerBounds.BlendKernel

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

def pair (k r d : ℕ) := ∑ i ∈ letters k r,
  if i ≤ d ∧ d-i ∈ letters k r then edge k r i (d-i) else 0

def single (k r d : ℕ) := if d ∈ letters k r then mass k r d else 0

def diag (b d : ℕ) := if b < d then (2*b+1-d:ℕ) else 0

lemma block_diag (k r b d : ℕ) :
    (∑ i ∈ letters k r, if i ≤ d ∧ d-i ∈ letters k r then block b i (d-i) else 0)
      ≤ (diag b d:ℝ) := by
  let S := (letters k r).filter fun i => i ≤ d ∧ d-i ∈ letters k r
  rw [← sum_filter]
  change (∑ i ∈ S, block b i (d-i)) ≤ _
  unfold block
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  by_cases hd : b < d
  · rw [diag,if_pos hd]
    have hs : S.filter (fun i => i ≤ b ∧ d-i ≤ b ∧ b < i+(d-i)) ⊆ Icc (d-b) b := by
      intro i hi
      simp only [mem_filter,mem_Icc] at hi ⊢
      omega
    apply (card_le_card hs).trans
    rw [Nat.card_Icc]
    omega
  rw [diag,if_neg hd,le_zero_iff,card_eq_zero]
  apply eq_empty_iff_forall_not_mem.mpr
  intro i hi
  simp only [S,mem_filter] at hi
  omega

lemma pair_le (k r d : ℕ) : pair k r d ≤ ((diag k d:ℝ) + diag (k+2*r) d)/2 := by
  unfold pair
  have ha := block_diag k r k d
  have hb := block_diag k r (k+2*r) d
  rw [← sum_filter] at ha hb ⊢
  simp only [edge,← sum_div,sum_add_distrib]
  linarith

lemma boundary (h : Size k r) (hd : d ≤ k+2*r) : single k r d + pair k r d ≤ d := by
  have hp := pair_le k r d
  have hk := h.large
  have hr := h.pos
  rw [diag,diag,if_neg (not_lt.mpr hd),Nat.cast_zero,add_zero] at hp
  unfold single
  by_cases hl : d ≤ k
  · rw [if_neg (not_lt.mpr hl),Nat.cast_zero] at hp
    split
    · rename_i hi
      linarith [(mass_bounds h hi).2.1]
    linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hi : d ∈ letters k r := mem_Icc.mpr ⟨by omega,hd⟩
  rw [if_pos hi,mass_formula,if_neg hl,if_pos hd]
  rw [if_pos (lt_of_not_ge hl)] at hp
  have hu : ((2*k+1-d:ℕ):ℝ) ≤ d := Nat.cast_le.mpr (by omega)
  have hv : (degree (k+2*r) (6*r) d:ℝ) ≤ d := Nat.cast_le.mpr (min_le_left _ _)
  linarith

end RulerInterval.Blend
#print axioms RulerInterval.Blend.boundary
