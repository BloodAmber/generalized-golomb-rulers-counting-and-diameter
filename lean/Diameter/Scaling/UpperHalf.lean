import Diameter.Scaling.UniformPeak
import Diameter.Scaling.ShortCancellation

open Finset Real Filter Topology
namespace RulerScaling
noncomputable section

def band (n : ℕ) := Icc (n/2+1) n

variable {n : ℕ} {b : ℕ → ℝ} {V δ κ : ℝ}
local notation "T" => (n+2)
local notation "A" => scaleFactor T b
local notation "a" => letterMass T b

lemma PeakBound.regular (q : PeakBound n b V δ)
    (hb : ∀ i, 1 ≤ i → i ≤ n+1 → 0 ≤ b i) : Regular T b :=
  ⟨by omega,hb,q.pos,q.strict⟩

theorem PeakBound.band_mass (q : PeakBound n b V δ)
    (hb : ∀ i, 1 ≤ i → i ≤ n+1 → 0 ≤ b i)
    (hn : 1 ≤ n) (hk : 0 ≤ κ) (hv : 0 ≤ V)
    (low : ∀ x ∈ band n, κ * V ≤ b x) :
    (κ/4)*A ≤ ∑ x ∈ band n, a x := by
  have r := q.regular hb
  have hA := scaleFactor_pos r.size r.pos r.strict
  have ha := letterMass_nonneg r.size r.nn r.pos r.strict
  have hcard : n+1 ≤ 4*(band n).card := by
    rw [band,Nat.card_Icc]
    omega
  have hreal : (n:ℝ)+1 ≤ 4*((band n).card:ℝ) := by exact_mod_cast hcard
  apply le_of_mul_le_mul_left _ hA
  calc
    _ = κ/4 * A^2 := by ring
    _ ≤ κ/4 * (((n:ℝ)+1)*V) := mul_le_mul_of_nonneg_left q.sq (by positivity)
    _ ≤ κ/4 * ((4*((band n).card:ℝ))*V) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hreal hv) (by positivity)
    _ = ∑ _x ∈ band n, κ*V := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      obtain ⟨hl,hr⟩ := mem_Icc.mp hx
      have h1 : 1 ≤ x := by omega
      have h2 : x ≤ T-1 := by omega
      have ht : tailMass T b x ≤ A := by
        rw [tailMass_eq_threshold_sum r.size r.pos r.strict h1 h2,
          scaleFactor_eq_sum r.size r.pos r.strict]
        exact sum_le_sum fun y _ => by split <;> simp [ha]
      refine (low x hx).trans ?_
      rw [← letterMass_mul_tailMass r.size r.pos r.strict h1 h2,mul_comm]
      exact mul_le_mul_of_nonneg_right ht (ha x)

end
end RulerScaling
#print axioms RulerScaling.PeakBound.band_mass
