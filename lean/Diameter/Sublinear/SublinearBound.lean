import Diameter.Sublinear.SublinearRows

namespace Sublinear
open Finset
variable {K : ℕ} {g w : ℕ → ℝ} {δ : ℝ}

lemma upper_residual (hg : ∀ j ∈ upper K, g j = 0)
    (hn : ∀ j ∈ Icc 1 K, 0 ≤ g j)
    (hs : ∑ j ∈ Icc 1 K, g j ≤ 2*δ*K)
    (hw : ∀ i ∈ upper K, (i:ℝ) ≤ w i ∧ w i ≤ i + 2*δ*K)
    (hd : 0 ≤ δ) (i : ℕ) (hi : i ∈ upper K) :
    |residual K g w i| ≤ 4*δ*(upper K).card := by
  have h := mem_Icc.mp hi
  have he : (Icc 1 K).filter (fun j => K < i+j) = Icc (K+1-i) K := by
    ext; simp only [mem_filter,mem_Icc]; omega
  have hsub : Icc (K+1-i) K ⊆ Icc 1 K := by
    intro j hj; simp only [mem_Icc] at hj ⊢; omega
  have hl := sum_nonneg (s:=Icc (K+1-i) K) (fun j hj => hn j (hsub hj))
  have hu := (sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hn j hj)).trans hs
  have hc : (K:ℝ) ≤ 2*(upper K).card := by
    exact_mod_cast (show K ≤ 2*(upper K).card by unfold upper; rw [Nat.card_Icc]; omega)
  unfold residual
  simp only [base,hg i hi,add_zero,← sum_filter,he,sum_add_distrib,sum_const,
    nsmul_eq_mul,mul_one,Nat.card_Icc,show K+1-(K+1-i)=i by omega]
  rw [abs_le]
  constructor <;> linarith [(hw i hi).1,(hw i hi).2,mul_le_mul_of_nonneg_left hc hd]

theorem kernel_bounds (hg : ∀ j ∈ upper K, g j = 0)
    (hn : ∀ j ∈ Icc 1 K, 0 ≤ g j)
    (hs : ∑ j ∈ Icc 1 K, g j ≤ 2*δ*K)
    (hw : ∀ i ∈ upper K, (i:ℝ) ≤ w i ∧ w i ≤ i + 2*δ*K)
    (hd : 0 ≤ δ) {i j : ℕ} (hi : i ∈ Icc 1 K) (hj : j ∈ Icc 1 K)
    (h : K < i+j) :
    1-12*δ ≤ kernel K g w i j ∧ kernel K g w i j ≤ 1+12*δ+g i+g j := by
  unfold kernel base
  rw [if_pos h]
  split
  · next hx =>
      have hb := abs_le.mp (correction_bound _ _ (upper_residual hg hn hs hw hd)
        hx.1 hx.2)
      constructor <;> linarith [hb.1,hb.2,hn i hi,hn j hj]
  · constructor <;> linarith [hn i hi,hn j hj]

end Sublinear
#print axioms Sublinear.kernel_bounds
