import Counting.Interval.CriticalCost

noncomputable section
namespace RulerInterval.Critical
open Finset Real Filter Layers.Scale Deletion MarkTilt Soft
open scoped Topology
variable {f : ℕ → ℕ} {r s c a t β : ℝ} {K n x : ℕ}

def rate (c r : ℝ) (K : ℕ) :=
  let l := (log K)⁻¹
  let j := (K:ℝ)⁻¹
  (24+4*c)*((log K)^2/K) + 3*l^2*(c+2*l) +
    r*(c/6*(1-j^2) - (1-j)*l/4) +
    factor r K*(log K/K + halfBasel/c + 16/c^2*l) +
    factor |r| K*(halfBasel/(c-3*l) + 16/c^2*l)

lemma rate_limit (hc : 0 < c) (r : ℝ) :
    Tendsto (rate c r) atTop (𝓝 (π^2/6/c+c*r/6)) := by
  have h (d : ℕ) : Tendsto (fun K : ℕ => (log K)^d/(K:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 d one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl := log_limit.inv_tendsto_atTop
  have hj := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have hs := (hl.const_mul 3).const_sub c
  rw [mul_zero,sub_zero] at hs
  have h1 := ((h 2).const_mul (24+4*c)).add (((hl.pow 2).const_mul 3).mul ((hl.const_mul 2).const_add c))
  have h2 := ((((hj.pow 2).const_sub 1).const_mul (c/6)).sub
    (((hj.const_sub 1).mul hl).div_const 4)).const_mul r
  have h3 := (factor_limit r).mul (((h 1).add_const (halfBasel/c)).add (hl.const_mul (16/c^2)))
  have h4 := (factor_limit |r|).mul (((tendsto_const_nhds (x:=halfBasel)).div hs hc.ne').add
    (hl.const_mul (16/c^2)))
  have ht := ((h1.add h2).add h3).add h4
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,one_mul,sub_zero,zero_div,
    add_zero,zero_add,pow_one,mul_one] at ht
  rw [show r*(c/6)+halfBasel/c+halfBasel/c = π^2/6/c+c*r/6 by unfold halfBasel; ring] at ht
  exact ht

set_option maxHeartbeats 800000 in
lemma expand_rate (hc : 0 < c) (hp : 0 < (K:ℝ)) (hl : 0 < log K)
    (hu : 4 ≤ c*log K) (r : ℝ) :
    let β := c*log K/K
    let a := β/4
    rate c r K * size K = (24+4*c)*K*log K +
      3*(unit 2 K)^2*(β*K+2) +
      (factor r K-1)*bulk β K +
      factor r K*(K + K*(halfBasel/β) + 1/a^2) +
      factor |r| K*(K*(halfBasel/(β-3/K)) + 1/a^2) := by
  dsimp only [rate,size,unit]
  simp only [add_mul]
  congr 1
  · congr 1
    · congr 1
      · field_simp
        ring
      · rw [factor,add_sub_cancel_left,bulk]
        field_simp
        ring
    · rw [mul_assoc]
      congr 1
      field_simp
      ring
  · rw [mul_assoc]
    congr 1
    rw [← sub_div]
    have hd : 0 < c*log K-3 := by linarith
    rw [show c-3*(log K)⁻¹ = (c*log K-3)/log K by field_simp]
    field_simp
    ring

end RulerInterval.Critical
#print axioms RulerInterval.Critical.rate_limit
