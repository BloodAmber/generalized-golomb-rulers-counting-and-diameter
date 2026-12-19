import Mathlib.Tactic

noncomputable section
namespace Sublinear
open Finset

def upper (K : ℕ) := Icc (K/2+1) K

def correction (S : Finset ℕ) (r : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (r i + r j) / S.card - (∑ k ∈ S, r k) / (S.card:ℝ)^2

lemma correction_sum (S : Finset ℕ) (r : ℕ → ℝ) {i : ℕ} (hi : i ∈ S) :
    ∑ j ∈ S, correction S r i j = r i := by
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
  simp only [correction,sum_sub_distrib,← sum_div,sum_add_distrib,sum_const,nsmul_eq_mul]
  field_simp
  ring

lemma correction_bound (S : Finset ℕ) (r : ℕ → ℝ) {a : ℝ}
    (hr : ∀ i ∈ S, |r i| ≤ a*S.card) {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) :
    |correction S r i j| ≤ 3*a := by
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
  have hs : |∑ k ∈ S, r k| ≤ a*(S.card:ℝ)^2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hr).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact le_of_eq (by ring)
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_div,abs_of_pos hp,abs_of_pos (by positivity : 0 < (S.card:ℝ)^2)]
  have ha : |r i + r j| / S.card ≤ 2*a :=
    (div_le_iff₀ hp).mpr (by linarith [abs_add_le (r i) (r j),hr i hi,hr j hj])
  linarith [(div_le_iff₀ (by positivity : 0 < (S.card:ℝ)^2)).mpr hs]

def base (K : ℕ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if K < i+j then 1 + g i + g j else 0

def residual (K : ℕ) (g w : ℕ → ℝ) (i : ℕ) :=
  w i - ∑ j ∈ Icc 1 K, base K g i j

def kernel (K : ℕ) (g w : ℕ → ℝ) (i j : ℕ) : ℝ :=
  base K g i j + if i ∈ upper K ∧ j ∈ upper K then
    correction (upper K) (residual K g w) i j else 0

lemma kernel_symm (K : ℕ) (g w : ℕ → ℝ) (i j : ℕ) :
    kernel K g w i j = kernel K g w j i := by
  unfold kernel base correction
  rw [Nat.add_comm i j]
  simp only [and_comm (a := i ∈ upper K)]
  split_ifs <;> ring

lemma kernel_support (K : ℕ) (g w : ℕ → ℝ) {i j : ℕ} (h : i+j ≤ K) :
    kernel K g w i j = 0 := by
  simp only [kernel,base,upper,mem_Icc,if_neg (not_lt.mpr h)]
  split <;> first | omega | simp

theorem kernel_rows {K : ℕ} {g w : ℕ → ℝ}
    (hg : ∀ j ∈ upper K, g j = 0)
    (hw : ∀ i ∈ Icc 1 (K/2), w i = i*(1+g i))
    {i : ℕ} (hi : i ∈ Icc 1 K) :
    ∑ j ∈ Icc 1 K, kernel K g w i j = w i := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  unfold kernel
  rw [sum_add_distrib]
  by_cases h : i ∈ upper K
  · simp only [h,true_and,← sum_filter]
    have he : (Icc 1 K).filter (· ∈ upper K) = upper K := by
      ext; simp only [upper,mem_filter,mem_Icc]; omega
    rw [he,correction_sum _ _ h,residual]
    ring
  · have hi' : i ≤ K/2 := by simp only [upper,mem_Icc] at h; omega
    simp only [h,false_and,↓reduceIte,sum_const_zero,add_zero,base,← sum_filter]
    have he : (Icc 1 K).filter (fun j => K < i+j) = Icc (K+1-i) K := by
      ext; simp only [mem_filter,mem_Icc]; omega
    rw [he,hw i (mem_Icc.mpr ⟨hl,hi'⟩)]
    calc
      _ = ∑ _j ∈ Icc (K+1-i) K, (1+g i) := by
        apply sum_congr rfl
        intro j hj
        have := mem_Icc.mp hj
        rw [hg j (mem_Icc.mpr (by omega)),add_zero]
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show K+1-(K+1-i)=i by omega]

end Sublinear
#print axioms Sublinear.kernel_rows
#print axioms Sublinear.kernel_symm
#print axioms Sublinear.kernel_support
#print axioms Sublinear.correction_bound
