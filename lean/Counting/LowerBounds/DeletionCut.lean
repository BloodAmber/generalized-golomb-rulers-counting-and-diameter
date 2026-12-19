import Counting.LowerBounds.DeletionEnvelope

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}

open Layers.Scale
variable {K : ℕ} {ε : ℝ}

def threshold (K : ℕ) := ⌊unit 2 K⌋₊

lemma threshold_limit : Tendsto threshold atTop atTop :=
  tendsto_nat_floor_atTop.comp (unit_limit 2)

lemma threshold_bounds : ∀ᶠ K in atTop, unit 2 K/2 ≤ threshold K ∧
    (threshold K:ℝ) ≤ unit 2 K ∧ (K:ℝ) ≤ (threshold K:ℝ)^2 := by
  filter_upwards [positive,(unit_limit 2).eventually (eventually_ge_atTop 2),
    (unit_limit 4).eventually (eventually_ge_atTop 4)] with K hk h2 h4
  have hl : unit 2 K/2 ≤ threshold K := by
    unfold threshold
    linarith [Nat.lt_floor_add_one (unit 2 K)]
  refine ⟨hl,Nat.floor_le (by linarith),le_trans ?_
    (pow_le_pow_left₀ (by linarith : 0 ≤ unit 2 K/2) hl 2)⟩
  obtain ⟨hp,hy⟩ := hk
  unfold unit at h4 ⊢
  rw [le_div_iff₀ (by positivity)] at h4
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h4 hp.le]

lemma long_control (hf : Near f) (hg : Near g) (he : 0 < ε) :
    ∀ᶠ K in atTop, ∀ i ≥ threshold K,
      unit 2 K/4 ≤ g i ∧ (f i:ℝ) ≤ (1+ε/(log K)^2)*g i := by
  have hε : 0 < ε/16 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hf.band hε).and (hg.band hε))
  filter_upwards [threshold_bounds,positive,threshold_limit.eventually (eventually_ge_atTop N)]
    with K ht hk hn
  intro i hi
  obtain ⟨⟨_,_,h1⟩,h2,_,h3⟩ := hN i (hn.trans hi)
  have hl : (threshold K:ℝ) ≤ i := Nat.cast_le.mpr hi
  have hy : log K ≤ 2*log i := by
    have hx := log_le_log hk.1 (ht.2.2.trans (pow_le_pow_left₀ (by positivity) hl 2))
    simpa [log_pow] using hx
  have hh := pow_le_pow_left₀ hk.2.le hy 2
  refine ⟨by linarith [ht.1],?_⟩
  rw [add_mul,one_mul,← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hk.2)]
  have ht' : (f i:ℝ)-g i ≤ |(f i:ℝ)-i| + |(g i:ℝ)-i| := by
    linarith [le_abs_self ((f i:ℝ)-i),neg_le_abs ((g i:ℝ)-i)]
  linarith only [mul_le_mul_of_nonneg_right ht' (sq_nonneg (log K)),h1,h3,
    mul_le_mul_of_nonneg_left h2 he.le,
    mul_le_mul_of_nonneg_left hh (abs_nonneg ((f i:ℝ)-i)),
    mul_le_mul_of_nonneg_left hh (abs_nonneg ((g i:ℝ)-i))]

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.long_control
