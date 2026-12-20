import Counting.Interval.MarkTiltEstimate
import Counting.LowerBounds.LayerThird

noncomputable section
namespace RulerInterval.MarkTilt
open Finset Real Soft
variable {a t : ℝ} {n x y K : ℕ}

open Greedy Filter Layers.Scale
open scoped Topology
variable {c u : ℝ}

def size (K : ℕ) := (K:ℝ)^2/log K
def deficit (K : ℕ) (A : Finset ℕ) := ((K:ℝ)^2/2-A.card)*log K/size K

def correction (c : ℝ) (K : ℕ) :=
  (24+4*c)*(log K)^2/K + halfBasel/c +
    halfBasel/(c-3*(log K)⁻¹) + 16/c^2*(log K)⁻¹

lemma correction_limit (hc : 0 < c) :
    Tendsto (correction c) atTop (𝓝 (π^2/6/c)) := by
  have hh : Tendsto (fun K : ℕ => (log K)^2/(K:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := log_limit.inv_tendsto_atTop
  have hs := (hl.const_mul 3).const_sub c
  rw [mul_zero,sub_zero] at hs
  have ht := ((((hh.const_mul (24+4*c)).add_const (halfBasel/c)).add
    ((tendsto_const_nhds (x:=halfBasel)).div hs hc.ne')).add (hl.const_mul (16/c^2)))
  rw [mul_zero,zero_add,mul_zero,add_zero,
    show halfBasel/c+halfBasel/c=π^2/6/c by unfold halfBasel; ring] at ht
  exact ht.congr fun K => by simp only [correction,mul_div_assoc,Pi.inv_apply,Pi.div_apply]

lemma expand (hc : 0 < c) (hp : 0 < (K:ℝ)) (hl : 0 < log K)
    (hu : 4 ≤ c*log K) :
    let β := c*log K/K
    correction c K * size K = (24+4*c)*K*log K +
      K*(halfBasel/β) + K*(halfBasel/(β-3/K)) + 1/(β/4)^2 := by
  dsimp only [correction,size]
  have hd : 0 < c*log K-3 := by linarith
  have h1 : 0 < c-3*(log K)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact sub_pos.mpr ((div_lt_iff₀ hl).mpr (by linarith))
  rw [← sub_div]
  simp only [add_mul]
  congr 1
  · congr 1
    · field_simp
      ring
    · rw [← div_eq_mul_inv,← mul_div_cancel_right₀ c hl.ne',← sub_div]
      field_simp
      ring
  · field_simp
    ring

end RulerInterval.MarkTilt
#print axioms RulerInterval.MarkTilt.correction_limit
#print axioms RulerInterval.MarkTilt.expand
