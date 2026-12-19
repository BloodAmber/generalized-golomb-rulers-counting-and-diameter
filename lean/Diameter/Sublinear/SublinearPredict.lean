import Diameter.SublinearBounds.SublinearCandidates

noncomputable section
namespace Sublinear.Settings
open Finset Real Saturation Adjacency
variable (s : Settings)

def extra (i : s.Letter) := bump s.K s.δ i.val
def baseRate (i : s.Letter) := (1+81/1000000+s.extra i)/s.H i
def cost (d : ℕ) (g : List ℕ) (i : s.Letter) :=
  ∑ k ∈ s.candidates d g i, s.extra k / s.H i

lemma extra_nonneg (i : s.Letter) : 0 ≤ s.extra i := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp (s.index i)
  unfold extra bump
  split
  · exact sub_nonneg.mpr (one_le_rpow ((one_le_div (by positivity : 0 < (i.val:ℝ))).mpr
      (by exact_mod_cast hr)) s.lower)
  · exact le_rfl

lemma baseRate_pos (i : s.Letter) : 0 < s.baseRate i := by
  have := s.extra_nonneg i
  exact div_pos (by positivity) (s.H_pos _)

lemma extra_sum : ∑ k : s.Letter, s.extra k ≤ 2*s.δ*s.K := by
  have hsub : Icc (s.L+1) s.K ⊆ Icc 1 s.K := by
    intro i hi; simp only [mem_Icc] at hi ⊢; omega
  unfold extra
  rw [← sum_subtype (Icc (s.L+1) s.K) (fun _ => Iff.rfl) (bump s.K s.δ)]
  refine (sum_le_sum_of_subset_of_nonneg hsub ?_).trans
    (bump_sum s.lower (by linarith [s.upperBound]) s.size)
  intro i hi _
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  unfold bump
  split
  · exact sub_nonneg.mpr (one_le_rpow ((one_le_div (by positivity : 0 < (i:ℝ))).mpr
      (by exact_mod_cast hr)) s.lower)
  · exact le_rfl

lemma rate_upper (z i : s.Letter) :
    s.P z i ≤ s.baseRate z + s.extra i/s.H z := by
  unfold P baseRate
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (s.H_pos _).le
  by_cases h : s.K < z.val+i.val
  · have hb := (density_bounds s.lower (by linarith [s.upperBound])
      (by norm_num : (0:ℝ) ≤ 1/100000) (s.index z) (s.index i) h).2
    unfold J weight extra
    linarith [s.upperBound]
  · unfold J weight
    rw [density_zero _ _ (le_of_not_gt h)]
    linarith [s.extra_nonneg z,s.extra_nonneg i]

lemma cost_term {d : ℕ} {g : List ℕ} (z i k : s.Letter)
    (hk : k ∈ s.candidates d (g++[i.val]) i) :
    s.P z i * (s.extra k/s.H i) ≤ s.baseRate z * (s.extra k/(49/100*s.K)) := by
  have hx := (mem_filter.mp hk).2.1
  have hp := s.H_pos i
  have hn := s.extra_nonneg k
  by_cases h : k.val ≤ s.K/2
  · have hh : s.extra i = 0 := bump_high _ _ _ (mem_Icc.mpr
      ⟨by omega,(mem_Icc.mp (s.index i)).2⟩)
    have h1 := s.rate_upper z i
    rw [hh,zero_div,add_zero] at h1
    have h2 : 49/100*s.K ≤ s.H i := by
      have h3 : (s.K:ℝ) ≤ 2*i.val := by exact_mod_cast (show s.K ≤ 2*i.val by omega)
      exact le_trans (by linarith [Nat.cast_nonneg i.val (α:=ℝ)])
        (retained_bounds s.lower s.upperBound s.cut (s.index i)).1
    have := s.size
    exact mul_le_mul h1 (div_le_div_of_nonneg_left hn (by positivity) h2)
      (by positivity) (s.baseRate_pos z).le
  · have hz : s.extra k = 0 := by unfold extra bump; rw [if_neg h]
    simp [hz]

theorem cost_bound {d : ℕ} {g : List ℕ} (z : s.Letter)
    (hg : AdjOk (s.K+1) g) (hd : 2*s.K < d) :
    ∑ i : s.Letter, s.P z i * s.cost d (g++[i.val]) i ≤ 9*s.δ*s.baseRate z := by
  classical
  have hp := s.size
  have hz := s.baseRate_pos z
  calc
    _ = ∑ k : s.Letter, ∑ i ∈ univ.filter (fun i : s.Letter =>
          k ∈ s.candidates d (g++[i.val]) i), s.P z i * (s.extra k/s.H i) := by
      simp only [cost, mul_sum, sum_filter]
      rw [sum_comm]
      simp [candidates, sum_filter]
    _ ≤ ∑ k : s.Letter, 2 * (s.baseRate z * (s.extra k/(49/100*s.K))) := by
      refine sum_le_sum fun k _ => ?_
      refine (sum_le_sum fun i hi => s.cost_term z i k (mem_filter.mp hi).2).trans ?_
      rw [sum_const,nsmul_eq_mul]
      have := s.extra_nonneg k
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.previous_choices k hg hd) (by positivity)
    _ = 2 * s.baseRate z * ((∑ k : s.Letter, s.extra k)/(49/100*s.K)) := by
      rw [sum_div, mul_sum]
      apply sum_congr rfl
      intros; ring
    _ ≤ 2 * s.baseRate z * ((2*s.δ*s.K)/(49/100*s.K)) := by
      gcongr
      exact s.extra_sum
    _ ≤ _ := by
      have := s.lower
      field_simp
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hz.le this) (Nat.cast_nonneg s.K (α:=ℝ))]

theorem predict_bound {d : ℕ} {g : List ℕ} (z : s.Letter)
    (hg : AdjOk (s.K+1) g) (hd : 2*s.K < d) (N : s.Letter → ℝ)
    (hn : ∀ i : s.Letter, 0 < s.P z i →
      ((s.candidates d (g++[i.val]) i).card : ℝ) ≤ N i) :
    ∑ i : s.Letter, s.P z i * (∑ k ∈ s.candidates d (g++[i.val]) i, s.P i k) ≤
      (∑ i : s.Letter, s.P z i * (N i * s.baseRate i)) + 9*s.δ*s.baseRate z := by
  refine le_trans ?_ (add_le_add le_rfl (s.cost_bound z hg hd))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add]
  have hp : 0 ≤ s.P z i := (s.P_prob z).nonneg i
  rcases hp.eq_or_lt with he | hl
  · simp [← he]
  apply mul_le_mul_of_nonneg_left _ hl.le
  refine (sum_le_sum fun k _ => s.rate_upper i k).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (hn i hl) (s.baseRate_pos i).le) le_rfl

end Sublinear.Settings
#print axioms Sublinear.Settings.cost_term
#print axioms Sublinear.Settings.extra_sum
#print axioms Sublinear.Settings.cost_bound
#print axioms Sublinear.Settings.predict_bound
