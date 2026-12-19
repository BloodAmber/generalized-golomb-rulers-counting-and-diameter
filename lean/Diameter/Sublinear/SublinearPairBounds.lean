import Diameter.Sublinear.SublinearPairs

noncomputable section
namespace Sublinear.Settings
open Finset
variable (s : Settings) {u : ℕ}

lemma strip_count (hu : 1 ≤ u) (hn : 25*u ≤ s.K) :
    (s.K:ℝ)/10-2 ≤ ∑ i ∈ Icc u s.K, strip s.K i (s.K+u-i) := by
  unfold strip
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have he : (Icc u s.K).filter (fun i => 3*s.K < 10*i ∧ 5*i < 2*s.K ∧
      s.K < i+(s.K+u-i) ∧ 25*(i+(s.K+u-i)) ≤ 26*s.K) =
      Icc (3*s.K/10+1) ((2*s.K-1)/5) := by
    ext; simp only [mem_filter,mem_Icc]; omega
  rw [he,Nat.card_Icc]
  have h : s.K ≤ 10*((2*s.K-1)/5+1-(3*s.K/10+1))+20 := by omega
  have h' : (s.K:ℝ) ≤ 10*(((2*s.K-1)/5+1-(3*s.K/10+1):ℕ):ℝ)+20 := by
    exact_mod_cast h
  linarith

theorem pair_bound (hu : 1 ≤ u) (hk : u ≤ s.K) :
    s.Z*s.eventMass (s.pairHit u) ≤
      (1+(12*s.δ+8/100000))*((s.K:ℝ)-u+1)+4*s.δ*s.K := by
  refine (s.pair_diagonal hu).trans ?_
  calc
    _ ≤ ∑ i ∈ Icc u s.K, ((1+(12*s.δ+8/100000)) +
        (bump s.K s.δ i + bump s.K s.δ (s.K+u-i))) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl,hr⟩ := mem_Icc.mp hi
      have h := (density_bounds s.lower (by linarith [s.upperBound])
        (by norm_num : (0:ℝ) ≤ 1/100000) (K:=s.K) (i:=i) (j:=s.K+u-i)
        (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) (by omega)).2
      unfold weight
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.cast_sub (by omega),
        Nat.cast_add,Nat.cast_one]
      linarith [s.diagonal_bumps hu]

theorem pair_near (hu : 1 ≤ u) (hn : 25*u ≤ s.K) :
    s.Z*s.eventMass (s.pairHit u) ≤
      (1+12*s.δ)*((s.K:ℝ)-u+1)+4*s.δ*s.K - (1/100000)*(s.K/10-2:ℝ) := by
  refine (s.pair_diagonal hu).trans ?_
  calc
    _ ≤ ∑ i ∈ Icc u s.K, ((1+12*s.δ) +
        (bump s.K s.δ i + bump s.K s.δ (s.K+u-i)) -
        (1/100000)*strip s.K i (s.K+u-i)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl,hr⟩ := mem_Icc.mp hi
      have h := near_bound s.lower (by linarith [s.upperBound])
        (by norm_num : (0:ℝ) ≤ 1/100000) (K:=s.K) (i:=i) (j:=s.K+u-i)
        (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega)) (by omega) (by omega)
      unfold weight
      linarith
    _ ≤ _ := by
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,
        Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
      linarith [s.diagonal_bumps hu,s.strip_count hu hn]

end Sublinear.Settings
#print axioms Sublinear.Settings.pair_bound
#print axioms Sublinear.Settings.pair_near
