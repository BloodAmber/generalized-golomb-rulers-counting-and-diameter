import Diameter.Construction.CellScale
noncomputable section
namespace RulerGrid
open Real Filter Topology Sublinear
variable {p M u c : ℝ}

def factor (p M : ℝ) := (1/M)^(1/(p+1))
def coeff (p M : ℝ) := factor p M / M

lemma factor_pos (p : ℝ) (hm : 0 < M) : 0 < factor p M := by unfold factor; positivity

lemma tuning (hp : 0 < p) (hc : 0 < c) (hm : 0 < M) (hu : 0 < u) :
    c/u^p/c*(u*factor p M)^(p+1) = u/M := by
  have hq : 0 < p+1 := by positivity
  have hf : factor p M ^ (p+1) = 1/M := by
    rw [factor,← rpow_mul (by positivity),one_div,one_div,inv_mul_cancel₀ hq.ne',rpow_one]
  rw [mul_rpow hu.le (factor_pos p hm).le,hf,rpow_add_one hu.ne']
  field_simp
  ring

lemma tuned_size (hp : 0 < p) (hc : 0 < c) (hm : 0 < M) (hu : 0 < u) (E : ℝ) :
    Tendsto (fun n : ℕ => (volume p (c/u^p) (side p c (u*factor p M) n)*M-E)/n)
      atTop (𝓝 u) := by
  have h := size_limit hp hc (mul_pos hu (factor_pos p hm)) (c/u^p) M E
  rw [tuning hp hc hm hu,div_mul_cancel₀ _ hm.ne'] at h
  exact h

lemma tuned_diam (hp : 0 < p) (hc : 0 < c) (hm : 0 < M) (hu : 0 < u) (L E W : ℝ) :
    Tendsto (fun n : ℕ => (volume p (c/u^p) (side p c (u*factor p M) n)*L-E)*W*
      side p c (u*factor p M) n/((n:ℝ)*unitScale p c n))
      atTop (𝓝 (u^2*(coeff p M*L*W))) := by
  have h := diameter_limit hp hc (mul_pos hu (factor_pos p hm)) (c/u^p) L E W
  rw [tuning hp hc hm hu] at h
  convert h using 2
  unfold coeff
  ring

lemma tune_up {x y : ℝ} (h : x < y) : ∃ u : ℝ, 1 < u ∧ u^2*x < y := by
  have ht : Continuous (fun u : ℝ => u^2*x) := by fun_prop
  have pos : ∀ᶠ u : ℝ in 𝓝[>] 1, 1 < u := self_mem_nhdsWithin
  exact (pos.and ((ht.continuousAt.eventually (gt_mem_nhds
    (show (1:ℝ)^2*x < y by simpa using h))).filter_mono nhdsWithin_le_nhds)).exists

lemma tune_down {x y : ℝ} (h : y < x) : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ y < u^2*x := by
  have ht : Continuous (fun u : ℝ => u^2*x) := by fun_prop
  have pos : ∀ᶠ u : ℝ in 𝓝[<] 1, u < 1 := self_mem_nhdsWithin
  have hl : ∀ᶠ u : ℝ in 𝓝[<] 1, 0 < u :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  exact (hl.and (pos.and ((ht.continuousAt.eventually (lt_mem_nhds
    (show y < (1:ℝ)^2*x by simpa using h))).filter_mono nhdsWithin_le_nhds))).exists

end RulerGrid
#print axioms RulerGrid.tuned_diam
