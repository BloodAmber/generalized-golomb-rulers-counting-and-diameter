import Diameter.Sublinear.SublinearPowers

noncomputable section
namespace Sublinear
open Finset Real

def target (K : ℕ) (δ : ℝ) (i : ℕ) := (i:ℝ)*((K:ℝ)/i)^δ
def raw (K : ℕ) (δ : ℝ) := kernel K (bump K δ) (target K δ)

variable {K i j : ℕ} {δ : ℝ}

lemma bump_high (K : ℕ) (δ : ℝ) : ∀ i ∈ upper K, bump K δ i = 0 := by
  intro i hi
  have h := mem_Icc.mp hi
  exact if_neg (by omega)

lemma target_bounds (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hi : i ∈ Icc 1 K) :
    (i:ℝ) ≤ target K δ i ∧ target K δ i ≤ i + 2*δ*K := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  have hp : 0 < (i:ℝ) := by positivity
  have h : 1 ≤ (K:ℝ)/i := (one_le_div hp).mpr (by exact_mod_cast hr)
  have ht := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ (K:ℝ)/i - 1 by linarith) hd (by linarith)
  rw [add_sub_cancel] at ht
  unfold target
  refine ⟨le_mul_of_one_le_right hp.le (one_le_rpow h hd),?_⟩
  calc
    _ ≤ (i:ℝ)*(1+δ*((K:ℝ)/i-1)) := mul_le_mul_of_nonneg_left ht hp.le
    _ = (i:ℝ)+δ*K-δ*i := by field_simp; ring
    _ ≤ _ := by linarith [mul_nonneg hd hp.le,mul_nonneg hd (Nat.cast_nonneg K : (0:ℝ) ≤ K)]

theorem raw_rows (δ : ℝ) (hi : i ∈ Icc 1 K) :
    ∑ j ∈ Icc 1 K, raw K δ i j = target K δ i := by
  apply kernel_rows (bump_high K δ) _ hi
  intro k hk
  rw [target,bump,if_pos (mem_Icc.mp hk).2,add_sub_cancel]

theorem raw_bounds (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (hi : i ∈ Icc 1 K)
    (hj : j ∈ Icc 1 K) (h : K < i+j) :
    1-12*δ ≤ raw K δ i j ∧ raw K δ i j ≤ 1+12*δ+bump K δ i+bump K δ j := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  refine kernel_bounds (bump_high K δ) ?_ (bump_sum hd hu (by omega)) ?_ hd hi hj h
  · intro k hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    unfold bump
    split
    · exact sub_nonneg.mpr (one_le_rpow ((one_le_div (by positivity : 0 < (k:ℝ))).mpr
        (by exact_mod_cast hk2)) hd)
    · exact le_rfl
  · intro k hk
    have := mem_Icc.mp hk
    exact target_bounds hd hu (mem_Icc.mpr (by omega))

end Sublinear
#print axioms Sublinear.raw_rows
#print axioms Sublinear.raw_bounds
