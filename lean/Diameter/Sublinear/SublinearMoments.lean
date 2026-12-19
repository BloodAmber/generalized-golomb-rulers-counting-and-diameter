import Diameter.Sublinear.SublinearPowerSum
import Diameter.Sublinear.SublinearSpan

noncomputable section
namespace Sublinear.Settings
open Real Finset
variable (s : Settings)

lemma scaled_target {i : ℕ} (hi : 1 ≤ i) :
    (s.K:ℝ)^(-s.δ)*target s.K s.δ i = (i:ℝ)^(1-s.δ) := by
  have hk := s.size
  unfold target
  rw [rpow_neg (by positivity),div_rpow (by positivity) (by positivity),
    rpow_sub (by positivity),rpow_one]
  field_simp

lemma intact {i : ℕ} (hi : i ∈ Icc 1 (s.K-s.L)) :
    retained s.K s.L s.δ i = target s.K s.δ i := by
  have hl := s.cut
  have h := mem_Icc.mp hi
  have he := omitted_split (show s.L ≤ s.K by omega) (weight s.K s.δ i)
  have hz : ∑ j ∈ Icc 1 s.L, weight s.K s.δ i j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have := mem_Icc.mp hj
    exact density_zero _ _ (by omega)
  rw [hz,zero_add] at he
  exact he.trans (density_rows _ _ (mem_Icc.mpr (by omega)))

lemma moment_upper :
    (s.K:ℝ)^(-s.δ)*s.firstMoment ≤
      (s.K:ℝ)^(1-s.δ+1+1)/(1-s.δ+1+1) + (s.K:ℝ)^(1-s.δ+1) := by
  have hp : 0 < 1-s.δ+1 := by linarith [s.upperBound]
  refine le_trans ?_ (power_sum_bounds hp s.K).2
  unfold firstMoment
  rw [mul_sum]
  calc
    _ ≤ ∑ i : s.Letter, (i.val:ℝ)^(1-s.δ+1) := by
      apply sum_le_sum
      intro i _
      have hi : 0 < (i.val:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (s.index i)).1
      rw [rpow_add_one hi.ne',mul_left_comm,mul_comm (i.val:ℝ)]
      exact mul_le_mul_of_nonneg_right (s.scaled_H i) hi.le
    _ ≤ _ := by
      rw [← sum_subtype (Icc (s.L+1) s.K) (fun _ => Iff.rfl) (fun i => (i:ℝ)^(1-s.δ+1))]
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi; simp only [mem_Icc] at hi ⊢; omega
      · intros; positivity

lemma mass_lower :
    (s.K:ℝ)^(1-s.δ+1)/(1-s.δ+1) ≤
      (s.K:ℝ)^(-s.δ)*s.Z + 2*s.L*(s.K:ℝ)^(1-s.δ) := by
  let p := 1-s.δ
  let A := Icc (s.L+1) (s.K-s.L)
  let F := Icc 1 s.K
  have hp : 0 < p := by unfold p; linarith [s.upperBound]
  have hl := s.cut
  have hs : A ⊆ F := by
    intro i hi; simp only [A,F,mem_Icc] at hi ⊢; omega
  refine le_trans (power_sum_bounds hp s.K).1 ?_
  change ∑ i ∈ F, (i:ℝ)^p ≤ _
  rw [← sum_sdiff hs,add_comm]
  apply add_le_add
  · unfold Z H
    rw [← sum_subtype (Icc (s.L+1) s.K) (fun _ => Iff.rfl) (retained s.K s.L s.δ),mul_sum]
    refine le_trans (b:=∑ i ∈ A, (s.K:ℝ)^(-s.δ)*retained s.K s.L s.δ i) ?_ ?_
    · refine sum_le_sum fun i hi => ?_
      have h := mem_Icc.mp hi
      rw [s.intact (mem_Icc.mpr (by omega)),s.scaled_target (by omega)]
    · apply sum_le_sum_of_subset_of_nonneg
      · intro i hi; simp only [A,mem_Icc] at hi ⊢; omega
      · intro i hi _
        exact mul_nonneg (by positivity) (s.H_pos ⟨i,hi⟩).le
  · have hc : (F \ A).card = 2*s.L := by
      rw [card_sdiff hs]
      simp only [F,A,Nat.card_Icc]; omega
    refine le_trans (sum_le_sum fun i hi => rpow_le_rpow (Nat.cast_nonneg i)
      (Nat.cast_le.mpr (mem_Icc.mp (mem_sdiff.mp hi).1).2) hp.le) ?_
    rw [sum_const,nsmul_eq_mul,hc,Nat.cast_mul,Nat.cast_ofNat]

end Sublinear.Settings
#print axioms Sublinear.Settings.moment_upper
#print axioms Sublinear.Settings.mass_lower
