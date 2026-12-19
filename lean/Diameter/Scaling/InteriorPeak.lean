import Diameter.Scaling.SuperProfile

noncomputable section
open Real Filter Topology
namespace RulerScaling

lemma power_cut {p q c η : ℝ} {f : ℕ → ℝ} (hp : q < p) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => f i / (i:ℝ)^p) atTop (𝓝 c))
    (he : 0 < η) (hs : η < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 1 ≤ j → j ≤ n →
      f (j+1) ≤ (1+η)*c*(n:ℝ)^p*((j:ℝ)/n)^q := by
  let g := fun j : ℕ => f (j+1)/(j:ℝ)^(q-1)
  have hg : Tendsto (fun j : ℕ => g j / (j:ℝ)^(p-q+1)) atTop (𝓝 c) := by
    refine (shifted_power hf 1).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    unfold g
    rw [div_div,← rpow_add (by positivity : 0 < (j:ℝ)),
      show q-1+(p-q+1)=p by ring]
  filter_upwards [power_envelope (show 1 < p-q+1 by linarith) hc hg 0 he hs] with n hn
  intro j hj hjn
  have hj0 : 0 < (j:ℝ) := by positivity
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h := hn.1 j hj hjn
  unfold g at h
  simp only [Nat.add_zero] at h
  rw [div_le_iff₀ (by positivity),add_sub_cancel_right] at h
  refine h.trans_eq ?_
  rw [div_rpow hj0.le hn0.le,rpow_sub hn0,rpow_sub hj0,rpow_one]
  field_simp
  ring

lemma profile_rpow {n d : ℕ} {b : ℕ → ℝ} (hd : 1 ≤ d) (h : ProfileBound n d b)
    {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    ((j:ℝ)/n)^(1+1/(d:ℝ)) ≤ normProfile (n+2) b (j+1) := by
  have hn : 0 < n := by omega
  have h0 := normProfile_pos (T:=n+2) h.pos h.strict (i:=j+1) (by omega) (by omega)
  apply le_of_pow_le_pow_left₀ (by omega : d ≠ 0) h0.le
  rw [← rpow_natCast,← rpow_mul (by positivity : (0:ℝ) ≤ (j:ℝ)/n),
    show (1+1/(d:ℝ))*d = ((d+1:ℕ):ℝ) by push_cast; field_simp,
    rpow_natCast]
  simpa using h.lower (j+1) (by omega) (by omega)

theorem interior_peak {p q c η : ℝ} {f : ℕ → ℝ} (hp : 1 < p) (hq : q < p) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => f i / (i:ℝ)^p) atTop (𝓝 c))
    (he : 0 < η) (hs : η < 1) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ b, LayerData n f b →
    ∀ j : ℕ, 1 ≤ j → j < n →
      scaleFactor (n+2) b * letterMass (n+2) b (j+1) ≤
        (1+η)*c*(n:ℝ)^p*((j:ℝ)/n)^(q-(1+1/(d:ℝ))) := by
  filter_upwards [super_profile hp hc hf hd,power_cut hq hc hf he hs] with n hn hu
  intro b hb j hj hjn
  have h := hn b hb
  have hn0 : 0 < n := by omega
  have hx : 0 < (j:ℝ)/n := by positivity
  have h0 := normProfile_pos (T:=n+2) h.pos h.strict (i:=j+1) (by omega) (by omega)
  rw [scaleFactor_mul_letterMass (by omega) h.pos h.strict (by omega) (by omega),
    div_le_iff₀ h0,hb.fixed _ (by omega) hjn]
  refine (hu j hj hjn.le).trans ?_
  rw [rpow_sub hx,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (profile_rpow hd h hj hjn.le) (by positivity)

#print axioms interior_peak
end RulerScaling
