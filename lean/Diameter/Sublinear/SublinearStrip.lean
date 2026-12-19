import Diameter.Sublinear.SublinearKernel

noncomputable section
namespace Sublinear
open Finset

def strip (K i j : ℕ) : ℝ :=
  if 3*K < 10*i ∧ 5*i < 2*K ∧ K < i+j ∧ 25*(i+j) ≤ 26*K then 1 else 0

def shift (K i j : ℕ) : ℝ :=
  let a := K/5
  strip K (i-a) j + strip K i (j-a) - strip K i j - strip K (i-a) (j-a)

def change (K i j : ℕ) := shift K i j + shift K j i

lemma shift_sum {K a : ℕ} (f : ℕ → ℝ)
    (hf : ∀ i, f i ≠ 0 → 1 ≤ i ∧ i+a ≤ K) :
    ∑ i ∈ Icc 1 K, f (i-a) = ∑ i ∈ Icc 1 K, f i := by
  let S := (Icc 1 K).filter (fun i => f i ≠ 0)
  have he : (Icc 1 K).filter (fun i => f (i-a) ≠ 0) = S.image (· + a) := by
    ext i
    simp only [S,mem_filter,mem_image,mem_Icc]
    constructor
    · rintro ⟨h,h'⟩
      have := hf _ h'
      exact ⟨i-a,⟨by omega,h'⟩,by omega⟩
    · rintro ⟨j,⟨h,h'⟩,rfl⟩
      have := hf _ h'
      exact ⟨by omega,by simpa using h'⟩
  rw [← sum_filter_ne_zero,he,sum_image (by
    intro i _ j _ h
    exact Nat.add_right_cancel h)]
  simp only [Nat.add_sub_cancel]
  exact sum_filter_ne_zero _

lemma strip_interior {K i j : ℕ} (h : strip K i j ≠ 0) :
    (1 ≤ i ∧ i+K/5 ≤ K) ∧ (1 ≤ j ∧ j+K/5 ≤ K) := by
  unfold strip at h
  split at h <;> first | omega | contradiction

theorem change_sum (K i : ℕ) : ∑ j ∈ Icc 1 K, change K i j = 0 := by
  have row (x : ℕ) := shift_sum (K:=K) (a:=K/5) (strip K x)
    (fun _ h => (strip_interior h).2)
  have col (x : ℕ) := shift_sum (K:=K) (a:=K/5) (fun j => strip K j x)
    (fun _ h => (strip_interior h).1)
  simp only [change,shift,sum_add_distrib,sum_sub_distrib,row,col]
  ring

lemma shift_bound (K i j : ℕ) : |shift K i j| ≤ 4 := by
  have hb (x y : ℕ) : 0 ≤ strip K x y ∧ strip K x y ≤ 1 := by
    unfold strip; split <;> norm_num
  simp only [shift,abs_le]
  constructor <;> linarith [(hb (i-K/5) j).1,(hb (i-K/5) j).2,
    (hb i (j-K/5)).1,(hb i (j-K/5)).2,(hb i j).1,(hb i j).2,
    (hb (i-K/5) (j-K/5)).1,(hb (i-K/5) (j-K/5)).2]

lemma shift_near {K i j : ℕ} (h : 25*(i+j) ≤ 26*K) :
    shift K i j = -strip K i j := by
  have hz (x y : ℕ) (hxy : x+y ≤ K ∨ x=0 ∨ y=0) : strip K x y = 0 := by
    unfold strip; rw [if_neg (by omega)]
  simp only [shift,hz (i-K/5) j (by omega),hz i (j-K/5) (by omega),
    hz (i-K/5) (j-K/5) (by omega)]
  ring

end Sublinear
#print axioms Sublinear.change_sum
#print axioms Sublinear.shift_bound
#print axioms Sublinear.shift_near
