import Diameter.Sublinear.SublinearMoment

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV RulerMixing
variable (s : Settings) {u : ℕ}

def pairHit (u : ℕ) (w : Fin 2 → s.Letter) :=
  decide ((w 0).val + (w 1).val = s.K+u)

theorem pair_diagonal (hu : 1 ≤ u) :
    s.Z * s.eventMass (s.pairHit u) ≤
      ∑ i ∈ Icc u s.K, weight s.K s.δ i (s.K+u-i) := by
  let T := univ.filter (fun w : Fin 2 → s.Letter => s.pairHit u w = true)
  let F := fun i : ℕ => weight s.K s.δ i (s.K+u-i)
  have he (w : Fin 2 → s.Letter) (hw : w ∈ T) :
      (w 0).val + (w 1).val = s.K+u :=
    of_decide_eq_true (mem_filter.mp hw).2
  have hj : Set.InjOn (fun w : Fin 2 → s.Letter => (w 0).val) T := by
    intro w hw v hv h
    have h1 := he w hw
    have h2 := he v hv
    change (w 0).val = (v 0).val at h
    funext i
    fin_cases i
    · exact Subtype.ext h
    · exact Subtype.ext (show (w 1).val = (v 1).val by omega)
  have hsub : T.image (fun w => (w 0).val) ⊆ Icc u s.K := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    have := he w hw
    have h0 := mem_Icc.mp (s.index (w 0))
    have h1 := mem_Icc.mp (s.index (w 1))
    exact mem_Icc.mpr (by omega)
  calc
    _ = ∑ i ∈ T.image (fun w => (w 0).val), F i := by
      unfold eventMass pushforward
      rw [mul_sum,sum_image hj]
      apply sum_congr rfl
      intro w hw
      have h := he w hw
      unfold F
      rw [show s.K+u-(w 0).val = (w 1).val by omega]
      change s.Z * (s.π (w 0) * (s.P (w 0) (w 1) * 1)) = s.J (w 0) (w 1)
      rw [mul_one,pair_mass,mul_div_cancel₀ _ s.Z_pos.ne']
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro i hi _
      obtain ⟨h1,h2⟩ := mem_Icc.mp hi
      exact weight_nonneg s.lower s.upperBound (mem_Icc.mpr (by omega))
        (mem_Icc.mpr (by omega))

lemma diagonal_bumps (hu : 1 ≤ u) :
    ∑ i ∈ Icc u s.K, (bump s.K s.δ i+bump s.K s.δ (s.K+u-i)) ≤ 4*s.δ*s.K := by
  have he : ∑ i ∈ Icc u s.K, bump s.K s.δ (s.K+u-i) =
      ∑ i ∈ Icc u s.K, bump s.K s.δ i := by
    apply sum_bij' (fun i _ => s.K+u-i) (fun j _ => s.K+u-j)
    all_goals intros; simp only [mem_Icc] at * <;> omega
  have hsub : Icc u s.K ⊆ Icc 1 s.K := by
    intro i hi; simp only [mem_Icc] at hi ⊢; omega
  have hn : ∀ j ∈ Icc 1 s.K, 0 ≤ bump s.K s.δ j := by
    intro j hj
    obtain ⟨hl,hr⟩ := mem_Icc.mp hj
    unfold bump
    split
    · exact sub_nonneg.mpr (Real.one_le_rpow ((one_le_div (by positivity : 0 < (j:ℝ))).mpr
        (by exact_mod_cast hr)) s.lower)
    · exact le_rfl
  have hb := (sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hn j hj)).trans
    (bump_sum s.lower (by linarith [s.upperBound]) s.size)
  rw [sum_add_distrib,he]
  linarith

end Sublinear.Settings
#print axioms Sublinear.Settings.pair_diagonal
#print axioms Sublinear.Settings.diagonal_bumps
