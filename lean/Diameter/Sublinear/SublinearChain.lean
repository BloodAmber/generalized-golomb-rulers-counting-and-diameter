import Diameter.Sublinear.SublinearTruncation
import Probability.Markov.Mixing

noncomputable section
namespace Sublinear
open Finset RulerWindowTV RulerMixing

structure Settings where
  K : ℕ
  L : ℕ
  δ : ℝ
  size : 0 < K
  cut : 1000000*L ≤ K
  lower : 0 ≤ δ
  upperBound : δ ≤ 1/1000000000

namespace Settings
variable (s : Settings)
abbrev Letter := ↥(Icc (s.L+1) s.K)
def H (i : s.Letter) := retained s.K s.L s.δ i.val
def J (i j : s.Letter) := weight s.K s.δ i.val j.val
def Z := ∑ i : s.Letter, s.H i
def π (i : s.Letter) := s.H i / s.Z
def P (i j : s.Letter) := s.J i j / s.H i

lemma index (i : s.Letter) : i.val ∈ Icc 1 s.K := by
  have := mem_Icc.mp i.property
  exact mem_Icc.mpr (by omega)

lemma row (i : s.Letter) : ∑ j : s.Letter, s.J i j = s.H i := by
  unfold H retained J
  exact (sum_subtype _ (fun _ => Iff.rfl) _).symm

lemma H_pos (i : s.Letter) : 0 < s.H i := by
  have hi := s.index i
  have hp := (mem_Icc.mp hi).1
  exact lt_of_lt_of_le (mul_pos (by norm_num) (Nat.cast_pos.mpr hp))
    (retained_bounds s.lower s.upperBound s.cut hi).1

lemma Z_pos : 0 < s.Z := by
  have hk := s.size
  have hl := s.cut
  let i : s.Letter := ⟨s.K,mem_Icc.mpr (by omega)⟩
  exact sum_pos (fun j _ => s.H_pos j) ⟨i,mem_univ _⟩

lemma J_nonneg (i j : s.Letter) : 0 ≤ s.J i j :=
  weight_nonneg s.lower s.upperBound (s.index i) (s.index j)

lemma P_prob (i : s.Letter) : IsProb (s.P i) where
  nonneg j := div_nonneg (s.J_nonneg i j) (s.H_pos i).le
  sum_eq_one := by
    unfold P
    rw [← sum_div,row,div_self (s.H_pos i).ne']

lemma π_prob : IsProb s.π where
  nonneg i := div_nonneg (s.H_pos i).le s.Z_pos.le
  sum_eq_one := by
    unfold π
    rw [← sum_div]
    exact div_self s.Z_pos.ne'

def chain : MarkovChain s.Letter := ⟨s.π,s.P,s.π_prob,s.P_prob⟩

theorem pair_mass (i j : s.Letter) : s.π i * s.P i j = s.J i j / s.Z := by
  unfold π P
  have := s.H_pos i
  have := s.Z_pos
  field_simp
  ring

theorem balance (i j : s.Letter) : s.π i * s.P i j = s.π j * s.P j i := by
  rw [pair_mass,pair_mass]
  unfold J weight
  rw [density_symm _ _ _ i.val j.val]

theorem stationary : IsStationary s.chain s.π where
  prob := s.π_prob
  inv := by
    funext i
    change ∑ j : s.Letter, s.π j * s.P j i = s.π i
    simp_rw [s.balance _ i]
    rw [← mul_sum,(s.P_prob i).sum_eq_one,mul_one]

theorem support (i j : s.Letter) : 0 < s.P i j ↔ s.K < i.val+j.val := by
  unfold P J weight
  rw [lt_div_iff₀ (s.H_pos i),zero_mul]
  constructor
  · intro h
    by_contra! hh
    rw [density_zero _ _ hh] at h
    exact lt_irrefl _ h
  · exact density_pos s.lower s.upperBound (s.index i) (s.index j)

end Settings
end Sublinear
#print axioms Sublinear.Settings.stationary
#print axioms Sublinear.Settings.balance
#print axioms Sublinear.Settings.support
