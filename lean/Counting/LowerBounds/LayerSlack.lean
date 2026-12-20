import Counting.LowerBounds.LayerVariational
import Counting.LowerBounds.LowerProbability

noncomputable section
namespace RulerInterval.Layers
open Finset Real Greedy
variable {k s K n L : ℕ} {B : Finset ℕ} {w : ℕ → ℝ} {η : ℝ}
local notation "U" => ((k+s:ℕ):ℝ)
local notation "p" => w (k+s)
local notation "A" => mixingCost k s w
local notation "Z" => inventory L B w
local notation "J" => Icc L (k+s)

lemma Profile.upper_mass (h : Profile k s L B w) :
    ((J).card:ℝ) ≤ U ∧ Z ≤ U^2 ∧ U^2 ≤ A ∧ p ≤ 1 := by
  have hl := h.low
  have hj : ((J).card:ℝ) ≤ U := Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega)
  have hp : p ≤ 1 := (single_le_sum h.nonneg h.top).trans h.total.le
  refine ⟨hj,?_,?_,hp⟩
  · have he : (∑ i ∈ J, degree J B w i) = Z := h.total_mass
    rw [← he,pow_two]
    have hu : ∀ i ∈ J, degree J B w i ≤ U := fun i hi => by
      simpa using (h.mass hi).2
    apply (sum_le_sum hu).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hj (by positivity)
  · have ht := h.top_pos
    unfold mixingCost
    rw [← Nat.cast_add,le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.le hp)

lemma Profile.errors (h : Profile k s L B w) {c : ℝ} (hc' : 1/2 ≤ c) (hu : 2 ≤ U) (hn : (n:ℝ) ≤ U^4)
    (he : 0 < η) (he' : η ≤ 1/6) (ht : 192*log U ≤ η^2*(p*L)) :
    ((J).card:ℝ) * exp (-(log (1+η)*η*(p*L))) +
      n*exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) ≤ 2/U^2 := by
  have hp := h.top_pos
  have hl : p*L ≤ U := by
    have := h.small
    have := h.pos
    exact (mul_le_of_le_one_left (by positivity) h.upper_mass.2.2.2).trans
      (Nat.cast_le.mpr (by omega))
  have hk : U ≤ 2*k := by
    exact_mod_cast (show k+s ≤ 2*k by have := h.narrow; omega)
  have hx : 0 < U := by linarith
  have hc : 1/4 ≤ c*k/U := by
    rw [le_div_iff₀ hx]
    linarith [mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α:=ℝ) k)]
  have hh := scaled_prob hu (Nat.cast_nonneg n) hn (by positivity) hl he (by linarith)
    (by norm_num) (by norm_num) hc (by linarith)
  rw [div_mul_cancel₀ _ hx.ne'] at hh
  exact (add_le_add_right (mul_le_mul_of_nonneg_right h.upper_mass.1 (exp_pos _).le) _).trans hh

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.errors
