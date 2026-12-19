import Diameter.Sublinear.SublinearChain

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV RulerMixing
variable (s : Settings)

def high := univ.filter (fun i : s.Letter => s.K < 2*i.val)

lemma high_card : s.K ≤ 2*s.high.card := by
  have hl := s.cut
  have he : s.high.image Subtype.val = Icc (s.K/2+1) s.K := by
    ext j
    simp only [mem_image,high,mem_filter,mem_univ,true_and,mem_Icc]
    constructor
    · rintro ⟨i,h,rfl⟩
      have := mem_Icc.mp i.property
      omega
    · intro h
      exact ⟨⟨j,mem_Icc.mpr (by omega)⟩,by dsimp; omega,rfl⟩
  rw [← card_image_of_injective s.high Subtype.val_injective,he,Nat.card_Icc]
  omega

lemma high_pos : (0:ℝ) < s.high.card :=
  Nat.cast_pos.mpr (by have := s.high_card; have := s.size; omega)

def ν (j : s.Letter) := if j ∈ s.high then 1/(s.high.card:ℝ) else 0

lemma ν_prob : IsProb s.ν where
  nonneg j := by unfold ν; split <;> positivity
  sum_eq_one := by
    unfold ν
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      ← mul_div_assoc,mul_one,div_self s.high_pos.ne']

lemma active_lower (i j : s.Letter) (h : s.K < i.val+j.val) :
    (4/5:ℝ)/s.K ≤ s.P i j := by
  have hk : (0:ℝ) < s.K := Nat.cast_pos.mpr s.size
  have hd := s.lower
  have hu := s.upperBound
  have hx : (9/10:ℝ) ≤ s.J i j := by
    have hb := (density_bounds hd (by linarith) (by norm_num : (0:ℝ) ≤ 1/100000)
      (s.index i) (s.index j) h).1
    unfold J weight
    linarith
  have ht : s.H i ≤ (i.val:ℝ) + 2*s.δ*s.K :=
    (retained_bounds hd hu s.cut (s.index i)).2.trans
      (target_bounds hd (by linarith) (s.index i)).2
  have hi : (i.val:ℝ) ≤ s.K := Nat.cast_le.mpr (mem_Icc.mp (s.index i)).2
  unfold P
  rw [div_le_div_iff₀ hk (s.H_pos i)]
  linarith [mul_le_mul_of_nonneg_right hu hk.le,mul_le_mul_of_nonneg_right hx hk.le]

lemma high_step (i j : s.Letter) (hi : i ∈ s.high) (hj : j ∈ s.high) :
    (2/5:ℝ)/s.high.card ≤ s.P i j := by
  have h1 := (mem_filter.mp hi).2
  have h2 := (mem_filter.mp hj).2
  refine le_trans ?_ (s.active_lower i j (by omega))
  rw [div_le_div_iff₀ s.high_pos (Nat.cast_pos.mpr s.size)]
  have h : (s.K:ℝ) ≤ 2*s.high.card := by exact_mod_cast s.high_card
  linarith

lemma high_mass (i : s.Letter) : 2/5 ≤ ∑ j ∈ s.high, s.P i j := by
  by_cases hi : i ∈ s.high
  · have h := sum_le_sum (s:=s.high) (fun j hj => s.high_step i j hi hj)
    rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ s.high_pos.ne'] at h
    exact h
  · have he : ∑ j ∈ s.high, s.P i j = ∑ j, s.P i j := by
      apply sum_subset (subset_univ _)
      intro j _ hj
      simp only [high,mem_filter,mem_univ,true_and,not_lt] at hi hj
      exact le_antisymm (le_of_not_gt fun h => by have := (s.support i j).mp h; omega)
        ((s.P_prob i).nonneg j)
    rw [he,(s.P_prob i).sum_eq_one]
    norm_num

theorem minorization : DoeblinMinorization s.chain 2 (4/25) s.ν where
  k_pos := by decide
  α_nonneg := by norm_num
  α_le_one := by norm_num
  ν_prob := s.ν_prob
  lower_bound i j := by
    by_cases hj : j ∈ s.high
    · rw [kernelPow_two,ν,if_pos hj]
      change _ ≤ ∑ y : s.Letter, s.P i y * s.P y j
      calc
        _ = (2/5)*((2/5:ℝ)/s.high.card) := by ring
        _ ≤ (∑ y ∈ s.high, s.P i y) * ((2/5:ℝ)/s.high.card) :=
          mul_le_mul_of_nonneg_right (s.high_mass i) (by positivity)
        _ ≤ ∑ y ∈ s.high, s.P i y * s.P y j := by
          rw [sum_mul]
          exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (s.high_step y j hy hj)
            ((s.P_prob i).nonneg y)
        _ ≤ _ := sum_le_univ_sum_of_nonneg fun y =>
          mul_nonneg ((s.P_prob i).nonneg y) ((s.P_prob y).nonneg j)
    · rw [ν,if_neg hj,mul_zero]
      exact kernelPow_nonneg s.chain 2 i j

theorem window_tv (start : s.Letter) (gap r : ℕ) :
    tv (pushforward (lastR gap r) (markovRunFrom s.chain start (gap+r)))
      (markovPathFromDist s.chain s.π r) ≤ (21/25:ℝ)^((gap+1)/2) := by
  rw [show (21/25:ℝ) = 1-4/25 by norm_num]
  exact tv_window_markovRunFrom_stationary_le_doeblin s.chain s.minorization
    s.stationary start gap r

end Sublinear.Settings
#print axioms Sublinear.Settings.high_mass
#print axioms Sublinear.Settings.ν_prob
#print axioms Sublinear.Settings.window_tv
