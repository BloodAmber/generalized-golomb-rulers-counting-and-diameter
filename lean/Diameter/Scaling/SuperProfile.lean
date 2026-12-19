import Diameter.Scaling.CoreShift
import Diameter.Scaling.PowerEnvelope

noncomputable section
open Real Filter Topology
namespace RulerScaling

/-- The last type may have a partially filled multiplicity. -/
structure LayerData (n : ℕ) (f b : ℕ → ℝ) : Prop where
  fixed : ∀ a, 1 ≤ a → a ≤ n → b a = f a
  pos : 0 < b (n+1)
  large : (n:ℝ)*b 1 ≤ b (n+1)

structure ProfileBound (n d : ℕ) (b : ℕ → ℝ) : Prop where
  pos : ∀ i, 1 ≤ i → i ≤ n+1 → 0 < excess (n+2) b i
  strict : ∀ i, 1 ≤ i → i < n+1 → b i < excess (n+2) b i
  lower : ∀ i, 2 ≤ i → i ≤ n+1 →
    (((i-1:ℕ):ℝ)/n)^(d+1) ≤ (normProfile (n+2) b i)^d

lemma core_ratios {p c : ℝ} {f : ℕ → ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => f i / (i:ℝ)^p) atTop (𝓝 c))
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ b, LayerData n f b →
    ∀ a, 1 ≤ a → a ≤ n →
      0 < excess (n+2) b a ∧
      b a / excess (n+2) b a ≤ (1+1/(2*d:ℝ))/((n+1-a:ℕ):ℝ) := by
  let η : ℝ := 1/(12*d:ℝ)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he : 0 < η := by unfold η; positivity
  have hs : η < 1 := (div_lt_one (by positivity : (0:ℝ) < 12*d)).mpr (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (power_envelope hp hc hf 1 he hs)
  filter_upwards [eventually_ge_atTop (2*N+2)] with n hn
  intro b h a ha ha'
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have htop : b 1 < b (n+1) := by
    have := h.pos
    nlinarith [h.large]
  by_cases h1 : a = 1
  · subst a
    rw [excess_one (by omega),show n+2-1=n+1 by omega,Nat.add_sub_cancel]
    refine ⟨h.pos,(div_le_div_iff₀ h.pos (by positivity)).mpr ?_⟩
    rw [mul_comm (b 1)]
    exact h.large.trans (le_mul_of_one_le_left h.pos.le (by simp))
  let i := a-1
  let j := n-i
  let l := max i j
  have hi : 1 ≤ i := by unfold i; omega
  have hj : 1 ≤ j := by unfold j i; omega
  have hsum : i+j=n := by unfold j i; omega
  have hidx : i+1=a := by unfold i; omega
  have hl : N ≤ l := by unfold l; omega
  have hl' : 0 < l := hi.trans (le_max_left _ _)
  have hv : Envelope (core f) l η (c*(l:ℝ)^(p-1)) := by
    obtain ⟨hlo,hup⟩ := hN l hl
    unfold Envelope core
    simp only [← mul_assoc]
    exact ⟨hlo,hup⟩
  have hh := envelope_ratio (b:=b) hi hj hd he.le (le_refl η)
    (by positivity : 0 < c*(l:ℝ)^(p-1)) (by rw [hsum]; exact h.fixed) hv
    (by rw [hsum]; exact htop.le)
  rw [hsum,hidx,show j=n+1-a by omega] at hh
  exact hh

#print axioms core_ratios

theorem super_profile {p c : ℝ} {f : ℕ → ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => f i / (i:ℝ)^p) atTop (𝓝 c))
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, ∀ b, LayerData n f b → ProfileBound n d b := by
  filter_upwards [core_ratios hp hc hf hd,eventually_ge_atTop 2] with n hn hn'
  intro b hb
  have h := hn b hb
  have hT : 2 ≤ n+2 := by omega
  have hpos (i) (hi : 1 ≤ i) (hi' : i ≤ n+1) : 0 < excess (n+2) b i := by
    by_cases h1 : i = n+1
    · rw [h1,← show n+2-1 = n+1 by omega,excess_top hT]
      exact hb.pos
    exact (h i hi (by omega)).1
  refine ⟨hpos,?_,?_⟩
  · intro i hi hi'
    by_cases he : i = n
    · subst i
      have hh := excess_diff_identity (T:=n+2) b (i:=2) (by omega) (by omega)
      rw [show n+2-2 = n by omega,show 2-1=1 by decide,excess_one hT] at hh
      have hs := excess_symm (n+2) b (i:=2) (by omega) (by omega)
      rw [show n+2-2 = n by omega] at hs
      have hn0 : (2:ℝ) ≤ n := by exact_mod_cast hn'
      have ht : b 1 < b (n+1) := by nlinarith [hb.large,hb.pos]
      rw [show n+2-1=n+1 by omega] at hh
      linarith
    obtain ⟨hg,hr⟩ := h i hi (by omega)
    have hh := step_factor_pos (k:=n+1-i) hd (by omega) hr
    exact (div_lt_one hg).mp (by linarith)
  · intro i hi hi'
    have hr (j) (hj : 1 ≤ j) (hj' : j+2 < n+2) :
        b j / excess (n+2) b j ≤ (1+1/(2*d:ℝ))/((n+2-j-1:ℕ):ℝ) := by
      rw [show n+2-j-1=n+1-j by omega]
      exact (h j hj (by omega)).2
    exact (normProfile_power_lower_one hT hd hr hi hi').2

#print axioms super_profile
end RulerScaling
