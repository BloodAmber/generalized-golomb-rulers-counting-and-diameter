import Diameter.Scaling.ShortSaving

open Finset Real Filter Topology
namespace RulerScaling
noncomputable section

lemma lower_growth {p c : ℝ} {f : ℕ → ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => f i / (i:ℝ)^p) atTop (𝓝 c))
    {e : ℝ} (he : 0 < e) (he' : e < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℕ, n ≤ 2*x → ∀ t : ℝ, 0 ≤ t → t*n ≤ x →
      (1-e)*t^p*(c*(n:ℝ)^p) ≤ f x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hf.eventually
    (lt_mem_nhds (show (1-e)*c < c by nlinarith)))
  filter_upwards [eventually_ge_atTop (2*N+2)] with n hn
  intro x hx t ht htx
  have hx' : 0 < x := by omega
  have hl : (1-e)*c < f x / (x:ℝ)^p := hN x (by omega)
  calc
    _ = (1-e)*c*(t*(n:ℝ))^p := by rw [Real.mul_rpow ht (by positivity)]; ring
    _ ≤ (1-e)*c*(x:ℝ)^p := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) htx (by linarith))
      (mul_nonneg (by linarith) hc.le)
    _ ≤ _ := ((lt_div_iff₀ (by positivity : 0 < (x:ℝ)^p)).mp hl).le

lemma band_growth {p c : ℝ} {f : ℕ → ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => f i / (i:ℝ)^p) atTop (𝓝 c)) :
    ∀ᶠ n : ℕ in atTop, ∀ b, LayerData n f b → ∀ e : ℝ, e < 1 →
      ∀ x ∈ band n, ((1/2:ℝ)^p/4)*((1+e)*c*(n:ℝ)^p) ≤ b x := by
  filter_upwards [lower_growth hp hc hf (by norm_num : (0:ℝ)<1/2) (by norm_num)] with n hn
  intro b h e he x hx
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  rw [h.fixed x (by omega) hr]
  have h2 : (n:ℝ) ≤ 2*x := by exact_mod_cast (show n ≤ 2*x by omega)
  apply le_trans _ (hn x (by omega) (1/2) (by norm_num) (by linarith))
  have hpos : 0 ≤ (1/2:ℝ)^p * c * (n:ℝ)^p := by positivity
  linarith [mul_nonneg (sub_nonneg.mpr he.le) hpos]

lemma PeakBound.basic {n : ℕ} {b : ℕ → ℝ} {V δ : ℝ} (q : PeakBound n b V δ)
    (hb : ∀ i, 1 ≤ i → i ≤ n+1 → 0 ≤ b i) (hv : 0 ≤ V) (u : ℕ) :
    shortCost (n+2) b u ≤ V := by
  have r := q.regular hb
  have hA := scaleFactor_pos r.size r.pos r.strict
  have peak : ∀ z ∈ Icc 1 (n+2-1), letterMass (n+2) b z ≤ V/scaleFactor (n+2) b := by
    intro z hz
    obtain ⟨hl,hr⟩ := mem_Icc.mp hz
    rw [le_div_iff₀ hA,mul_comm]
    exact q.peak z hl hr
  have h := r.cancel_short u (div_nonneg hv hA.le) peak (fun _ => 0)
    (fun _ _ => div_nonneg hv hA.le) (by simp)
    (fun _ _ z hz _ => by simpa using peak z hz)
  simpa [shortCost,mul_div_cancel₀ _ hA.ne'] using h

end
end RulerScaling
#print axioms RulerScaling.band_growth
#print axioms RulerScaling.PeakBound.basic
