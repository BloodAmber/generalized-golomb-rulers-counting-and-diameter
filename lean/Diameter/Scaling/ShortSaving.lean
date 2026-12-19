import Diameter.Scaling.UpperHalf
open Finset Real
namespace RulerScaling
noncomputable section

def shortCost (T : ℕ) (b : ℕ → ℝ) (u : ℕ) :=
  (∑ x ∈ Icc 1 (T-1), b x * hit T b 0 x (T+u)) +
  (∑ x ∈ Icc 1 (T-1), ∑ y ∈ Icc 1 (T-1),
    b x * transitionKernel T b x y * hit T b x y (T+u))

variable {n : ℕ} {b : ℕ → ℝ} {V δ κ : ℝ}
local notation "T" => (n+2)
local notation "A" => scaleFactor T b
local notation "a" => letterMass T b

theorem PeakBound.saving (q : PeakBound n b V δ)
    (hb : ∀ i, 1 ≤ i → i ≤ n+1 → 0 ≤ b i)
    (hn : 8 ≤ n) (hk : 0 ≤ κ) (hv : 0 ≤ V) (hd : 0 < δ)
    (low : ∀ x ∈ band n, κ * V ≤ b x)
    {u : ℕ} (hu : 8*u ≤ n) :
    shortCost T b u ≤ (1-κ/4*(1-(3/4:ℝ)^δ))*V := by
  have r := q.regular hb
  have hA := scaleFactor_pos r.size r.pos r.strict
  let C := V/A
  let t := (3/4:ℝ)^δ
  have hc : 0 ≤ C := div_nonneg hv hA.le
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hd.le
  let s := fun x => if x ∈ band n then C*(1-t) else 0
  have peak : ∀ z ∈ Icc 1 (T-1), a z ≤ C := by
    intro z hz
    obtain ⟨hl,hr⟩ := mem_Icc.mp hz
    rw [show C = V/A from rfl, le_div_iff₀ hA,mul_comm]
    exact q.peak z hl hr
  have h := r.cancel_short u hc peak s (by
    intro x _
    unfold s
    split
    · nlinarith
    · exact hc) (by
    intro x _ hx
    exact if_neg fun he => by have := (mem_Icc.mp he).1; omega) (by
    intro x _ z hz he
    unfold s
    split
    next hx =>
      obtain ⟨hl,hr⟩ := mem_Icc.mp hx
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show z ≠ 0 by omega)
      have hj : (j:ℝ)/n ≤ 3/4 := by
        rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
        have hh : 4*(j:ℝ) ≤ 3*n := by exact_mod_cast (show 4*j ≤ 3*n by omega)
        linarith
      rw [show C-C*(1-t) = V*t/A by unfold C; ring,le_div_iff₀ hA,mul_comm]
      exact (q.interior j (by omega) (by omega)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hj hd.le) hv)
    · simpa using peak z hz)
  have he : (∑ x ∈ Icc 1 (T-1), a x * s x) = (∑ x ∈ band n, a x) * (C*(1-t)) := by
    rw [sum_mul]
    symm
    apply sum_subset_zero_on_sdiff (by
      intro x hx
      obtain ⟨hl,hr⟩ := mem_Icc.mp hx
      exact mem_Icc.mpr ⟨by omega,by omega⟩)
    · intro x hx
      simp [s,(mem_sdiff.mp hx).2]
    · intro x hx
      simp [s,hx]
  rw [he] at h
  have hh := mul_le_mul_of_nonneg_right (q.band_mass hb (by omega) hk hv low)
    (mul_nonneg hc (sub_nonneg.mpr ht'))
  have e : A*C = V := mul_div_cancel₀ _ hA.ne'
  change shortCost T b u + _ ≤ A*C at h
  change shortCost T b u ≤ (1-κ/4*(1-t))*V
  rw [← e]
  linarith

end
end RulerScaling
#print axioms RulerScaling.PeakBound.saving
