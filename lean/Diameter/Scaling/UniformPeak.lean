import Diameter.Scaling.InteriorPeak
import Diameter.Scaling.EndpointPeak

noncomputable section
open Real Filter Topology
namespace RulerScaling

/-- At threshold n+2 the first n counts agree with f. The top count may be partial. -/
structure ThickLayer (n : ℕ) (f b : ℕ → ℝ) : Prop extends LayerData n f b where
  top : b (n+1) ≤ f (n+1)
  enough : ((n:ℝ)+1)*b 1 ≤ b (n+1)

structure PeakBound (n : ℕ) (b : ℕ → ℝ) (V δ : ℝ) : Prop where
  pos : ∀ i, 1 ≤ i → i ≤ n+1 → 0 < excess (n+2) b i
  strict : ∀ i, 1 ≤ i → i < n+1 → b i < excess (n+2) b i
  sq : scaleFactor (n+2) b ^ 2 ≤ ((n:ℝ)+1)*V
  peak : ∀ i, 1 ≤ i → i ≤ n+1 →
    scaleFactor (n+2) b * letterMass (n+2) b i ≤ V
  interior : ∀ j, 1 ≤ j → j < n →
    scaleFactor (n+2) b * letterMass (n+2) b (j+1) ≤ V*((j:ℝ)/n)^δ

theorem uniform_peak {p c η : ℝ} {f : ℕ → ℝ}
    (hp : 1 < p) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => f i / (i:ℝ)^p) atTop (𝓝 c))
    (he : 0 < η) (hs : η < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ b, ThickLayer n f b →
      PeakBound n b ((1+η)*c*(n:ℝ)^p) ((p-1)/4) := by
  obtain ⟨d,hd⟩ := exists_nat_gt (4/(p-1))
  have hδ : 0 < (p-1)/4 := by linarith
  have hd0 : (0:ℝ) < d := lt_trans (div_pos (by norm_num) (by linarith)) hd
  have hd1 : 1 ≤ d := Nat.cast_pos.mp hd0
  have hd' : 1/(d:ℝ) < (p-1)/4 := by
    rw [div_lt_iff₀ hd0]
    linarith [(div_lt_iff₀ (by linarith : 0 < p-1)).mp hd]
  have hhi := (shifted_power hf 1).eventually
    (gt_mem_nhds (show c < (1+η)*c by nlinarith))
  filter_upwards [super_profile hp hc hf hd1,interior_peak hp
    (by linarith : (p+1)/2 < p) hc hf he hs hd1,hhi,eventually_ge_atTop 2]
    with n h1 h2 h3 hn
  intro b hb
  let V := (1+η)*c*(n:ℝ)^p
  have hv : 0 < V := by unfold V; positivity
  have h := h1 b hb.toLayerData
  have hi (j : ℕ) (hj : 1 ≤ j) (hj' : j < n) :
      scaleFactor (n+2) b * letterMass (n+2) b (j+1) ≤ V*((j:ℝ)/n)^((p-1)/4) := by
    have hu : (j:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hj'.le)
    exact (h2 b hb.toLayerData j hj hj').trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge (by positivity) hu (by linarith)) hv.le)
  have hr (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i ≤ n+1) :
      scaleFactor (n+2) b * letterMass (n+2) b i ≤ V := by
    by_cases htop : i = n+1
    · subst i
      rw [scaleFactor_mul_letterMass (by omega) h.pos h.strict (by omega) (by omega),
        show normProfile (n+2) b (n+1) = 1 from normProfile_top (T:=n+2) (by omega) b,div_one]
      exact hb.top.trans ((div_lt_iff₀ (by positivity : 0 < (n:ℝ)^p)).mp h3).le
    have hh := hi (i-1) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh
    exact hh.trans (mul_le_of_le_one_right hv.le (rpow_le_one (by positivity)
      ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr (by omega))) hδ.le))
  obtain ⟨hfirst,hscale⟩ := endpoint_peak (by omega : 1 ≤ n) h hb.pos hb.enough hr
  refine ⟨h.pos,h.strict,hscale,?_,hi⟩
  intro i hi1 hi2
  by_cases h0 : i=1
  · subst i; exact hfirst
  exact hr i (by omega) hi2

#print axioms uniform_peak
end RulerScaling
