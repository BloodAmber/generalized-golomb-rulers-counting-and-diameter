import Diameter.SmallExponent.CellOne
noncomputable section
namespace RulerGrid
open Finset Real
variable {H N W : ℕ}

def row (W : ℕ) (w : Finset ℕ → ℝ) (d : ℕ) :=
  total W w (fun P => (pairs P d:ℝ))

def profile (W H : ℕ) (w : Finset ℕ → ℝ) :=
  (∀ P ∈ patterns W, 0 ≤ w P) ∧
  (H:ℝ)^2-1 ≤ mass W w ∧ cost W w*W = (H:ℝ)^3 ∧
  ∀ d : ℕ, 0 < d → row W w d ≤ min (H:ℝ) d

lemma unscaled_mean (hH : 0 < H) (_hn : 0 < N) {d : ℕ} (hd : 0 < d) :
    avg (fun σ : Draw N H => (pairs (sampleGrid σ) d:ℝ)) ≤ (N:ℝ)/H := by
  unfold sampleGrid
  rw [lift_average (Subset.refl _) hH]
  have hl (k : ℕ) (_ : 0 < k) :
      (pairs (range N) k:ℝ) ≤ ((N:ℝ)/H)*H*(H:ℝ)^(0:ℝ)*(k:ℝ)^(0:ℝ) := by
    rw [rpow_zero,rpow_zero,mul_one,mul_one,div_mul_cancel₀ _ (by positivity)]
    simpa using (Nat.cast_le (α:=ℝ)).mpr (pairs_card (range N) k)
  simpa using jitter_mean_le hH le_rfl zero_le_one (by positivity) hl hd

theorem grid_profile (hH : 0 < H) (hn : 0 < N) (hw : N*H = W) :
    ∃ w, profile W H w := by
  subst W
  haveI : NeZero H := ⟨hH.ne'⟩
  let b := (N:ℝ)/(H:ℝ)^2
  have hb : 0 < b := by unfold b; positivity
  have he : b*H*(H:ℝ)^(1:ℝ) = N := by
    unfold b
    rw [rpow_one]
    field_simp
    ring
  let w := fun P => gridWeights N H P / b
  have ht (v : Finset ℕ → ℝ) :
      total (N*H) w v = avg (fun σ : Draw N H => v (retained σ))/b := by
    rw [← grid_total]
    simp only [total,w,div_mul_eq_mul_div,← sum_div]
  refine ⟨w,?_,?_,?_,?_⟩
  · intro P _
    unfold w gridWeights avg
    positivity
  · rw [mass,ht,le_div_iff₀ hb]
    apply le_trans _ (retained_mass hH one_pos le_rfl hb he)
    rw [rpow_one] at he
    linarith
  · rw [cost,ht,avg_const,Nat.cast_mul]
    unfold b
    field_simp
    ring
  intro d hd
  rw [row,ht,div_le_iff₀ hb]
  apply le_trans (b:=avg (fun σ : Draw N H => (pairs (sampleGrid σ) d:ℝ)))
  · unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact sum_le_sum fun σ _ => Nat.cast_le.mpr (pairs_mono (thin_sub _ _) _)
  rw [min_mul_of_nonneg _ _ hb.le]
  apply le_min
  · apply (unscaled_mean hH hn hd).trans_eq
    unfold b
    field_simp
    ring
  · simpa [mul_comm] using grid_mean hH one_pos le_rfl hb he hd

end RulerGrid
#print axioms RulerGrid.grid_profile
