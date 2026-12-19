import Diameter.Sublinear.SublinearScale
noncomputable section
namespace Sublinear.Settings
open Classical Finset Real RulerWindowTV
variable (s : Settings) {m : ℕ} {c η τ : ℝ}

lemma mix_cost (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1)
    (hm : (m:ℝ) ≤ (1-4*η)*c*(s.K:ℝ)^(-s.δ)*s.Z) :
    m*(1+η)*(2/(s.K:ℝ)^3) ≤ 8*c := by
  have hk : 1 ≤ (s.K:ℝ) := by exact_mod_cast s.size
  have hp : 0 < (s.K:ℝ) := by linarith
  have hr : (s.K:ℝ)^(-s.δ) ≤ 1 := by
    simpa using rpow_le_rpow_of_exponent_le hk (neg_nonpos.mpr s.lower)
  have hz := s.Z_pos
  have h : (m:ℝ) ≤ c*(2*(s.K:ℝ)^2) := by
    refine hm.trans (mul_le_mul ?_ s.Z_upper hz.le hc.le)
    calc
      _ ≤ c*1 := mul_le_mul (by nlinarith) hr (by positivity) hc.le
      _ = c := mul_one _
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have ht := mul_le_mul h (show 1+η ≤ 2 by linarith) (by positivity) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ c*(s.K:ℝ)^2 by positivity)]

theorem scaled_singles (f : ℕ → ℕ) (gap : ℕ) (hg : 40*log s.K ≤ (gap:ℝ))
    (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1) (_ht : 0 < τ)
    (hcut : τ*s.K ≤ (s.L:ℝ)+1)
    (hm : (m:ℝ) ≤ (1-4*η)*c*(s.K:ℝ)^(-s.δ)*s.Z)
    (hf : ∀ i : s.Letter, (1-η)*c*(i.val:ℝ)^(1-s.δ) ≤ f i.val)
    (hs : (gap:ℝ)+1+8*c ≤ η*c*τ*(s.K:ℝ)^(1-s.δ)) :
    ∑ w ∈ univ.filter (fun w : Fin m → s.Letter => s.shortFailure f w),
        markovPathDist s.chain m w ≤
      s.K * (((1+gap:ℕ):ℝ)*exp (-(log (1+η)*(η*c*τ*(s.K:ℝ)^(1-s.δ))/((1+gap:ℕ):ℝ)))) := by
  apply s.singles_bound f gap hg he
  intro i
  have hk : 0 < (s.K:ℝ) := Nat.cast_pos.mpr s.size
  have hi : 0 < (i.val:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (s.index i)).1
  have hl : (s.L:ℝ)+1 ≤ i.val := by exact_mod_cast (mem_Icc.mp i.property).1
  have hu : (i.val:ℝ) ≤ s.K := Nat.cast_le.mpr (mem_Icc.mp (s.index i)).2
  have hr : τ*(s.K:ℝ)^(1-s.δ) ≤ (i.val:ℝ)^(1-s.δ) := by
    rw [sub_eq_add_neg,rpow_add hk,rpow_add hi,rpow_one,rpow_one,← mul_assoc]
    exact mul_le_mul (hcut.trans hl)
      (rpow_le_rpow_of_nonpos hi hu (neg_nonpos.mpr s.lower)) (by positivity) hi.le
  rw [mul_add ((m:ℝ)*(1+η))]
  linarith [s.mean_bound i hc he he' hm,s.mix_cost hc he he' hm,hf i,
    mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ η*c)]

end Sublinear.Settings
#print axioms Sublinear.Settings.scaled_singles
