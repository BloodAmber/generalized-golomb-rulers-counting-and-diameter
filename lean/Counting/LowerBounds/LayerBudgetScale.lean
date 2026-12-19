import Counting.LowerBounds.LayerTailScale

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

lemma cost_limit {p : ℝ} (_hp : 0 < p) :
    ∀ᶠ K : ℕ in atTop, 4*slack K/p^2 < 1/4 := by
  have ht := (slack_limit.const_mul 4).div_const (p^2)
  rw [mul_zero,zero_div] at ht
  exact ht.eventually (gt_mem_nhds (by norm_num))

lemma budget {p A Z D : ℝ} (_hp : 0 < p) (he : 0 < slack K)
    (hc : 4*slack K/p^2 < 1/4)
    (hr : -(1/4:ℝ) < reserve a b D p K/(K:ℝ)^2)
    (hk : 0 < (K:ℝ)) (hs : shift b K ≤ K)
    (hm : A ≤ (2*(K:ℝ))^2/p^2)
    (hz : Z = (center b K:ℝ)*(center b K+1)/2 + (radius a K:ℝ)^2*D -
      cutoff K*((cutoff K:ℝ)-1)) :
    10*slack K*A < Z ∧ (K:ℝ)^2/2 + reserve a b D p K ≤ Z-9*slack K*A-1 := by
  have h1 : slack K*A ≤ 4*slack K/p^2*(K:ℝ)^2 := by
    apply (mul_le_mul_of_nonneg_left hm he.le).trans
    exact le_of_eq (by ring)
  have h2 : (K:ℝ)^2/2 + reserve a b D p K ≤ Z-9*slack K*A-1 := by
    have hT : (center b K:ℝ) = K-(shift b K:ℝ) := Nat.cast_sub hs
    unfold reserve
    rw [hz]
    have h3 : 0 ≤ (center b K:ℝ) := by positivity
    rw [hT] at h3 ⊢
    rw [show 36*slack K*(K:ℝ)^2/p^2 = 9*(4*slack K/p^2*(K:ℝ)^2) by ring]
    linarith only [h1,h3,sq_nonneg (shift b K:ℝ),Nat.cast_nonneg (α:=ℝ) (cutoff K)]
  exact ⟨by linarith [(lt_div_iff₀ (sq_pos_of_pos hk)).mp hr,
    mul_lt_mul_of_pos_right hc (sq_pos_of_pos hk)],h2⟩

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.budget
