import Counting.LowerBounds.BlendKernel

noncomputable section
namespace RulerInterval.Layers
open Finset Real Blend
variable {I B : Finset ℕ} {w : ℕ → ℝ} {a i j l b : ℕ}

def edgeMix (B : Finset ℕ) (w : ℕ → ℝ) (i j : ℕ) :=
  ∑ b ∈ B, w b * block b i j

def eligible (b a j : ℕ) : ℝ := if j ≤ b ∧ 2*b+2 ≤ a+j then 1 else 0

def room (B : Finset ℕ) (w : ℕ → ℝ) (a j : ℕ) :=
  ∑ b ∈ B, w b * eligible b a j

lemma room_nn (hw : ∀ b ∈ B, 0 ≤ w b) (a j : ℕ) : 0 ≤ room B w a j := by
  unfold room eligible
  exact sum_nonneg fun b hb => mul_nonneg (hw b hb) (by split <;> norm_num)

lemma short_end (hw : ∀ b ∈ B, 0 ≤ w b) (ha : i+j+l = a) (hi : i ≤ l) :
    edgeMix B w j i ≤ room B w a j := by
  refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (hw b hb)
  unfold block eligible
  split_ifs <;> norm_num1
  all_goals omega

def triplesAt (I : Finset ℕ) (E P : ℕ → ℕ → ℝ) (a j : ℕ) :=
  ∑ i ∈ I, ∑ l ∈ I, if i+j+l = a then E j i * P j l else 0

theorem middle_bound {P : ℕ → ℕ → ℝ} (hw : ∀ b ∈ B, 0 ≤ w b)
    (hn : ∀ i ∈ I, 0 ≤ P j i) (hp : ∑ i ∈ I, P j i ≤ 1)
    (hs : ∀ i ∈ I, ∀ l ∈ I, edgeMix B w j i * P j l = edgeMix B w j l * P j i) :
    triplesAt I (edgeMix B w) P a j ≤ 2 * room B w a j := by
  let R := room B w a j
  have hr : 0 ≤ R := room_nn hw _ _
  have h1 (i) (hi : i ∈ I) (l) (hl : l ∈ I) :
      (if i+j+l = a then edgeMix B w j i * P j l else 0) ≤
      (if i+j+l = a then R * P j i else 0) + (if i+j+l = a then R * P j l else 0) := by
    split
    · next he =>
        rcases le_total i l with h|h
        · exact le_add_of_nonneg_of_le (mul_nonneg hr (hn i hi))
            (mul_le_mul_of_nonneg_right (short_end hw he h) (hn l hl))
        rw [hs i hi l hl]
        exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (short_end hw (by omega : l+j+i=a) h) (hn i hi))
          (mul_nonneg hr (hn l hl))
    · simp
  have h2 (i) (hi : i ∈ I) :
      (∑ l ∈ I, if i+j+l = a then R * P j i else 0) ≤ R * P j i := by
    by_cases h : i+j ≤ a
    · simp only [show ∀ l, i+j+l = a ↔ l = a-(i+j) by intro; omega,sum_ite_eq']
      split
      · exact le_rfl
      exact mul_nonneg hr (hn i hi)
    simpa [show ∀ l, i+j+l ≠ a by intro; omega] using mul_nonneg hr (hn i hi)
  have h3 := sum_le_sum h2
  rw [← mul_sum] at h3
  have h4 := h3.trans (mul_le_of_le_one_right hr hp)
  unfold triplesAt
  apply (sum_le_sum fun i hi => sum_le_sum (h1 i hi)).trans
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun i l => if i+j+l = a then R * P j l else 0)]
  have he : (∑ l ∈ I, ∑ i ∈ I, if i+j+l = a then R * P j l else 0) =
      ∑ l ∈ I, ∑ i ∈ I, if l+j+i = a then R * P j l else 0 := by
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
    rw [show i+j+l = l+j+i by omega]
  rw [he,two_mul]
  exact add_le_add h4 h4

end RulerInterval.Layers
#print axioms RulerInterval.Layers.middle_bound
