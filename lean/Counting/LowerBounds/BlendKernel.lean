import Counting.LowerBounds.FiniteLower

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

/-- Average two symmetric adjacency matrices before normalizing the rows. -/
def block (b i j : ℕ) : ℝ :=
  if i ≤ b ∧ j ≤ b ∧ b < i+j then 1 else 0

def letters (k r : ℕ) := Icc (6*r) (k+2*r)
def edge (k r i j : ℕ) := (block k i j + block (k+2*r) i j)/2
def mass (k r i : ℕ) := ∑ j ∈ letters k r, edge k r i j
def prob (k r i j : ℕ) := edge k r i j / mass k r i

structure Size (k r : ℕ) : Prop where
  pos : 1 ≤ r
  large : 100*r ≤ k

lemma edge_symm (k r i j : ℕ) : edge k r i j = edge k r j i := by
  simp only [edge,block,Nat.add_comm j i]
  simp only [and_left_comm]

lemma edge_range (k r i j : ℕ) : 0 ≤ edge k r i j ∧ edge k r i j ≤ 1 := by
  unfold edge block
  split_ifs <;> norm_num

lemma supported (he : edge k r i j ≠ 0) : k < i+j := by
  by_contra hh
  simp [edge,block,hh,show ¬ k+2*r < i+j by omega] at he

lemma upper_edge (hi : i ∈ letters k r) (hj : j ∈ Ioc k (k+2*r)) :
    edge k r i j = 1/2 := by
  simp only [letters,mem_Icc,mem_Ioc] at hi hj
  simp [edge,block,show ¬ j ≤ k by omega,hi.2,hj.2,show k+2*r < i+j by omega]

lemma block_sum {b : ℕ} (hb : b ≤ k+2*r) :
    ∑ j ∈ letters k r, block b i j =
      if i ≤ b then (degree b (6*r) i:ℝ) else 0 := by
  by_cases hi : i ≤ b
  · unfold block
    rw [← sum_filter]
    have he : (letters k r).filter (fun j => i ≤ b ∧ j ≤ b ∧ b < i+j) =
        Icc (max (6*r) (b+1-i)) b := by
      ext
      simp only [letters,mem_filter,mem_Icc]
      omega
    rw [he,if_pos hi,sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
    unfold degree
    congr 1
    omega
  simp [block,hi]

lemma mass_formula (k r i : ℕ) :
    mass k r i = ((if i ≤ k then (degree k (6*r) i:ℝ) else 0) +
      (if i ≤ k+2*r then (degree (k+2*r) (6*r) i:ℝ) else 0))/2 := by
  rw [mass]
  simp only [edge,← sum_div,sum_add_distrib,block_sum (Nat.le_add_right k (2*r)),
    block_sum (le_refl (k+2*r))]

lemma mass_bounds (h : Size k r) (hi : i ∈ letters k r) :
    (r:ℝ) ≤ mass k r i ∧ mass k r i ≤ i ∧ mass k r i ≤ k := by
  have hk := h.large
  have hr := h.pos
  simp only [letters,mem_Icc] at hi
  rw [mass_formula,if_pos hi.2]
  have hl : (6:ℝ)*r ≤ degree (k+2*r) (6*r) i := by
    exact_mod_cast (show 6*r ≤ degree (k+2*r) (6*r) i by unfold degree; omega)
  have hu : (degree (k+2*r) (6*r) i:ℝ) ≤ k := by
    exact_mod_cast (show degree (k+2*r) (6*r) i ≤ k by unfold degree; omega)
  have hv : (degree (k+2*r) (6*r) i:ℝ) ≤ i := Nat.cast_le.mpr (min_le_left _ _)
  have hw : (degree k (6*r) i:ℝ) ≤ i := Nat.cast_le.mpr (min_le_left _ _)
  have hx : (degree k (6*r) i:ℝ) ≤ k := Nat.cast_le.mpr (by unfold degree; omega)
  split <;> refine ⟨?_,?_,?_⟩ <;> linarith [Nat.cast_nonneg (α:=ℝ) r,
    Nat.cast_nonneg (α:=ℝ) (degree k (6*r) i)]

lemma positive (h : Size k r) (hi : i ∈ letters k r) : 0 < mass k r i :=
  lt_of_lt_of_le (Nat.cast_pos.mpr h.pos) (mass_bounds h hi).1

lemma stochastic (h : Size k r) (hi : i ∈ letters k r) :
    ∑ j ∈ letters k r, prob k r i j = 1 := by
  unfold prob
  rw [← sum_div]
  exact div_self (positive h hi).ne'

lemma flux (h : Size k r) (hi : i ∈ letters k r) (j : ℕ) :
    mass k r i * prob k r i j = edge k r i j := by
  rw [prob,mul_div_cancel₀ _ (positive h hi).ne']

end RulerInterval.Blend
#print axioms RulerInterval.Blend.mass_bounds
#print axioms RulerInterval.Blend.stochastic
