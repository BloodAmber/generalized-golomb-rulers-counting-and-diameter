import Diameter.Grid.CellCompare
noncomputable section
namespace RulerGrid
open Real Finset Classical
variable {h N : ℕ} {p b : ℝ}

def sampleGrid (σ : Draw N h) := (range N).image (lifted σ)
def retained (σ : Draw N h) := thin (sampleGrid σ) 2

lemma grid_mean (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1)
    (hb : 0 < b) (he : b*h*(h:ℝ)^p = N) {d : ℕ} (hd : 0 < d) :
    avg (fun σ : Draw N h => (pairs (sampleGrid σ) d:ℝ)) ≤ b*(d:ℝ)^p := by
  unfold sampleGrid
  rw [lift_average (Subset.refl _) hh]
  apply jitter_mean_le hh hp.le hp' hb.le _ hd
  intro k hk
  rw [he]
  have ha := pairs_card (range N) k
  rw [card_range] at ha
  exact (Nat.cast_le.mpr ha).trans (le_mul_of_one_le_right (by positivity)
    (one_le_rpow (by exact_mod_cast hk) hp.le))

lemma retained_mass (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1)
    (hb : 0 < b) (he : b*h*(h:ℝ)^p = N) :
    (N:ℝ)-b ≤ avg (fun σ : Draw N h => ((retained σ).card:ℝ)) := by
  haveI : NeZero h := ⟨hh.ne'⟩
  have ht := grid_mean hh hp hp' hb he (d:=1) one_pos
  rw [Nat.cast_one,one_rpow,mul_one] at ht
  have ha : (N:ℝ) ≤ avg (fun σ : Draw N h => ((retained σ).card:ℝ)) +
      avg (fun σ : Draw N h => (pairs (sampleGrid σ) 1:ℝ)) := by
    conv_lhs => rw [← avg_const (X:=Draw N h) (N:ℝ)]
    rw [avg,avg,avg,← add_div,← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro σ _
    have hl := removed (sampleGrid σ) 2
    have hc : (sampleGrid σ).card = N := by
      rw [sampleGrid,card_image_of_injective _ (lift_strict σ).injective,card_range]
    rw [hc,show Ico 1 2 = ({1} : Finset ℕ) by decide,sum_singleton] at hl
    exact hl
  linarith

def gridWeights (N h : ℕ) (P : Finset ℕ) :=
  avg (fun σ : Draw N h => if retained σ = P then (1:ℝ) else 0)

lemma grid_total (N h : ℕ) (v : Finset ℕ → ℝ) :
    total (N*h) (gridWeights N h) v = avg (fun σ : Draw N h => v (retained σ)) := by
  unfold total gridWeights avg
  simp only [div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro σ _
  have h : retained σ ∈ patterns (N*h) := mem_filter.mpr
    ⟨mem_powerset.mpr ((thin_sub _ _).trans (lift_sub (Subset.refl (range N)) σ)),
      thin_spaced _ _⟩
  rw [sum_eq_single_of_mem _ h]
  · simp
  intro P _ he
  simp [Ne.symm he]

end RulerGrid
#print axioms RulerGrid.retained_mass
#print axioms RulerGrid.grid_total
