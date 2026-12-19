import Counting.LowerBounds.DeletionCut

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}

open Layers.Scale
variable {K : ℕ} {ε : ℝ}

lemma size_bounds (hf : Near f) :
    ∀ᶠ K : ℕ in atTop, (∑ i ∈ range (threshold K), (f i:ℝ)) ≤ 3*(unit 2 K)^2 ∧
      ∀ n : ℕ, (n:ℝ) ≤ ((K:ℝ)+1)^3/3 →
      ∀ A ∈ sets n f, (A.card:ℝ) ≤ 3*(K:ℝ)^2 := by
  obtain ⟨C,hc,hf'⟩ := hf.upper
  filter_upwards [threshold_bounds,(unit_limit 2).eventually (eventually_ge_atTop C),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (6+C))]
    with K ht hx hk
  constructor
  · have hu (i) (hi : i ∈ range (threshold K)) : (f i:ℝ) ≤ 3*unit 2 K := by
      have h : (i:ℝ) ≤ threshold K := Nat.cast_le.mpr (mem_range.mp hi).le
      linarith [hf' i,ht.2.1]
    apply (sum_le_sum hu).trans
    rw [sum_const,card_range,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right ht.2.1 (show 0 ≤ unit 2 K by linarith)]
  intro n hn A ha
  have hp : 1 ≤ (K:ℝ) := by linarith
  have h := gap_ceiling (by norm_num : (0:ℝ)<2) hc hp
    (show (n:ℝ) ≤ 2*((K:ℝ)+1)^3/3 by linarith [show 0 ≤ ((K:ℝ)+1)^3 by positivity])
    (fun i _ => hf' i) ha
  have hu : (A.card:ℝ) ≤ gaps A + (1:ℝ) := by
    exact_mod_cast (show A.card ≤ gaps A + 1 by unfold gaps; omega)
  linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) K),one_le_pow₀ hp (n:=2)]

lemma log_size (hk : 4 ≤ (K:ℝ)) (hn : (n:ℝ) ≤ ((K:ℝ)+1)^3/3) :
    log ((n:ℝ)+1) ≤ 4*log K := by
  have hu := pow_le_pow_left₀ (show 0 ≤ (K:ℝ)+1 by positivity)
    (show (K:ℝ)+1 ≤ 2*K by linarith) 3
  have hh : (n:ℝ)+1 ≤ (K:ℝ)^4 := by
    linarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ (K:ℝ)^3 by positivity),
      one_le_pow₀ (by linarith : 1 ≤ (K:ℝ)) (n:=3)]
  simpa [log_pow] using log_le_log (by positivity) hh

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.size_bounds
