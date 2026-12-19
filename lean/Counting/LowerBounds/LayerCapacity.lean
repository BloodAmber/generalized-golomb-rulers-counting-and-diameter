import Counting.LowerBounds.LayerBudget

noncomputable section
namespace RulerInterval.Layers
open Finset Real Blend
variable {I B : Finset ℕ} {w : ℕ → ℝ} {a i j l b : ℕ}

lemma linear_single (I B : Finset ℕ) (w : ℕ → ℝ) (a : ℕ) :
    singles I (edgeMix B w) a = ∑ b ∈ B, w b * singles I (block b) a := by
  by_cases ha : a ∈ I
  · simp only [singles,ha,if_true,edgeMix,mul_sum]
    rw [sum_comm]
  simp [singles,ha]

lemma linear_pair (I B : Finset ℕ) (w : ℕ → ℝ) (a : ℕ) :
    pairs I (edgeMix B w) a = ∑ b ∈ B, w b * pairs I (block b) a := by
  simp only [pairs,edgeMix,mul_sum,mul_ite,mul_zero]
  rw [sum_comm (s:=B)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases he : i+j=a <;> simp [he]

theorem capacity {P : ℕ → ℕ → ℝ} (hI : ∀ i ∈ I, 0 < i)
    (hw : ∀ b ∈ B, 0 ≤ w b) (ht : ∑ b ∈ B, w b = 1)
    (hn : ∀ j ∈ I, ∀ i ∈ I, 0 ≤ P j i) (hp : ∀ j ∈ I, ∑ i ∈ I, P j i ≤ 1)
    (hs : ∀ j ∈ I, ∀ i ∈ I, ∀ l ∈ I,
      edgeMix B w j i * P j l = edgeMix B w j l * P j i) (a : ℕ) :
    singles I (edgeMix B w) a + pairs I (edgeMix B w) a +
      (∑ j ∈ I, triplesAt I (edgeMix B w) P a j) ≤ a := by
  have h3 := sum_le_sum (s:=I) (fun j hj =>
    middle_bound (a:=a) hw (hn j hj) (hp j hj) (hs j hj))
  apply le_trans (add_le_add_left h3 _)
  rw [linear_single,linear_pair,← mul_sum]
  unfold room
  rw [sum_comm (s:=I)]
  simp_rw [← mul_sum]
  have he := sum_le_sum (s:=B) (fun b hb =>
    mul_le_mul_of_nonneg_left (layer_budget hI a b) (hw b hb))
  simp only [mul_add,sum_add_distrib,← sum_mul,ht,one_mul] at he
  simp_rw [mul_left_comm (w _) 2,← mul_sum] at he
  exact he

def kernel (I B : Finset ℕ) (w : ℕ → ℝ) (j i : ℕ) :=
  edgeMix B w j i / ∑ l ∈ I, edgeMix B w j l

theorem normalized_capacity (hI : ∀ i ∈ I, 0 < i)
    (hw : ∀ b ∈ B, 0 ≤ w b) (ht : ∑ b ∈ B, w b = 1) (a : ℕ) :
    singles I (edgeMix B w) a + pairs I (edgeMix B w) a +
      (∑ j ∈ I, triplesAt I (edgeMix B w) (kernel I B w) a j) ≤ a := by
  have hn (j i : ℕ) : 0 ≤ edgeMix B w j i := by
    unfold edgeMix block
    exact sum_nonneg fun b hb => mul_nonneg (hw b hb) (by split <;> norm_num)
  refine capacity hI hw ht ?_ ?_ ?_ a
  · exact fun j _ i _ => div_nonneg (hn j i) (sum_nonneg fun l _ => hn j l)
  · intro j _
    unfold kernel
    rw [← sum_div]
    exact div_self_le_one _
  · intro j _ i _ l _
    unfold kernel
    ring

end RulerInterval.Layers
#print axioms RulerInterval.Layers.normalized_capacity
