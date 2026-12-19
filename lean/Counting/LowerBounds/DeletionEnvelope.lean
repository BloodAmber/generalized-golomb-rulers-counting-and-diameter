import Counting.LowerBounds.DeletionCompare
import Counting.LowerBounds.LayerThird

noncomputable section
namespace RulerInterval.Deletion
open Finset Real Filter
open scoped Topology
variable {A B : Finset ℕ} {x d n : ℕ} {f g : ℕ → ℕ}

open Layers.Scale
variable {K : ℕ} {ε : ℝ}

def Near (f : ℕ → ℕ) :=
  Tendsto (fun i : ℕ => ((f i:ℝ)-i)*(log i)^2/i) atTop (𝓝 0)

lemma near_lm : Near Greedy.lmCap := by
  have h : Tendsto (fun i : ℕ => (log i)^2/(i:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  unfold Near
  have ht := h.neg
  rw [neg_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with i hi
  rw [Greedy.lmCap,Nat.cast_sub hi,Nat.cast_one]
  ring

lemma Near.band (h : Near f) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, (i:ℝ)/2 ≤ f i ∧ (f i:ℝ) ≤ 2*i ∧
      |(f i:ℝ)-i| *(log i)^2 ≤ ε*i := by
  unfold Near at h
  have ht := h.abs
  rw [abs_zero] at ht
  filter_upwards [positive,ht.eventually (gt_mem_nhds he),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    log_limit.eventually (eventually_ge_atTop 1)] with i hi h1 h2 hl
  rw [abs_div,abs_mul,abs_of_pos hi.1,abs_of_nonneg (sq_nonneg (log i)),div_lt_iff₀ hi.1] at h1 h2
  have hu := mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n:=2)) (abs_nonneg ((f i:ℝ)-i))
  have hb : |(f i:ℝ)-i| ≤ (i:ℝ)/2 := by linarith
  obtain ⟨hx,hy⟩ := abs_le.mp hb
  exact ⟨by linarith,by linarith [hi.1],h1.le⟩

lemma Near.upper (h : Near f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, (f i:ℝ) ≤ 2*i+C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.band one_pos)
  refine ⟨∑ i ∈ range N, (f i:ℝ),by positivity,?_⟩
  intro i
  by_cases hi : i < N
  · exact le_add_of_nonneg_of_le (by positivity)
      (single_le_sum (f:=fun j => (f j:ℝ)) (fun _ _ => by positivity) (mem_range.mpr hi))
  exact le_add_of_le_of_nonneg (hN i (by omega)).2.1 (by positivity)

end RulerInterval.Deletion
#print axioms RulerInterval.Deletion.near_lm
#print axioms RulerInterval.Deletion.Near.upper
