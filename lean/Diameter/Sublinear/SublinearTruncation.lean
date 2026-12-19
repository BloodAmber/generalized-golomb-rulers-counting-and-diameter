import Diameter.Sublinear.SublinearDensity
noncomputable section
namespace Sublinear
open Finset

def weight (K : ℕ) (δ : ℝ) := density K δ (1/100000)
def retained (K L : ℕ) (δ : ℝ) (i : ℕ) := ∑ j ∈ Icc (L+1) K, weight K δ i j

variable {K L i : ℕ} {δ : ℝ}

lemma omitted_split (hL : L ≤ K) (f : ℕ → ℝ) :
    ∑ j ∈ Icc 1 L, f j + ∑ j ∈ Icc (L+1) K, f j = ∑ j ∈ Icc 1 K, f j := by
  have he : Icc 1 L ∪ Icc (L+1) K = Icc 1 K := by
    ext; simp only [mem_union,mem_Icc]; omega
  rw [← sum_union (by rw [disjoint_left]; intro j; simp only [mem_Icc]; omega),he]

lemma weight_nonneg (hd : 0 ≤ δ) (hu : δ ≤ 1/1000000000)
    (hi : i ∈ Icc 1 K) {j : ℕ} (hj : j ∈ Icc 1 K) : 0 ≤ weight K δ i j := by
  rcases le_or_gt (i+j) K with h|h
  · exact (density_zero δ _ h).ge
  · exact (density_pos hd hu hi hj h).le

theorem retained_bounds (hd : 0 ≤ δ) (hu : δ ≤ 1/1000000000)
    (hL : 1000000*L ≤ K) (hi : i ∈ Icc 1 K) :
    (1-1/100000:ℝ)*i ≤ retained K L δ i ∧ retained K L δ i ≤ target K δ i := by
  have he := omitted_split (show L ≤ K by omega) (weight K δ i)
  change _ + retained K L δ i = _ at he
  rw [show ∑ j ∈ Icc 1 K, weight K δ i j = target K δ i from density_rows _ _ hi] at he
  have hsub : Icc 1 L ⊆ Icc 1 K := by
    intro j hj; simp only [mem_Icc] at hj ⊢; omega
  have hlo := (target_bounds hd (by linarith) hi).1
  have hn := sum_nonneg (s:=Icc 1 L) (fun j hj => weight_nonneg hd hu hi (hsub hj))
  refine ⟨?_,by linarith⟩
  by_cases h : i+L ≤ K
  · have hz : ∑ j ∈ Icc 1 L, weight K δ i j = 0 := by
      apply sum_eq_zero
      intro j hj
      have := mem_Icc.mp hj
      exact density_zero δ _ (by omega)
    linarith [Nat.cast_nonneg i (α:=ℝ)]
  have hb : bump K δ i = 0 := bump_high _ _ _ (mem_Icc.mpr
    ⟨by omega,(mem_Icc.mp hi).2⟩)
  have hg : ∀ j ∈ Icc 1 K, 0 ≤ bump K δ j := by
    intro j hj
    obtain ⟨hl,hr⟩ := mem_Icc.mp hj
    unfold bump
    split
    · exact sub_nonneg.mpr (Real.one_le_rpow ((one_le_div (by positivity : 0 < (j:ℝ))).mpr
        (by exact_mod_cast hr)) hd)
    · exact le_rfl
  have hm : ∑ j ∈ Icc 1 L, weight K δ i j ≤ ∑ j ∈ Icc 1 L, (2+bump K δ j) := by
    apply sum_le_sum
    intro j hj
    rcases le_or_gt (i+j) K with hj'|hj'
    · unfold weight
      rw [density_zero _ _ hj']
      linarith [hg j (hsub hj)]
    · have hx := (density_bounds hd (by linarith) (by norm_num : (0:ℝ) ≤ 1/100000)
        hi (hsub hj) hj').2
      unfold weight
      linarith
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hm
  have hk : 0 < K := (mem_Icc.mp hi).1.trans (mem_Icc.mp hi).2
  have hs := (sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hg j hj)).trans
    (bump_sum hd (by linarith) hk)
  have h1 : (1000000:ℝ)*L ≤ K := by exact_mod_cast hL
  have h2 : (K:ℝ) ≤ i+L := by exact_mod_cast (show K ≤ i+L by omega)
  linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg K (α:=ℝ))]

end Sublinear
#print axioms Sublinear.retained_bounds
