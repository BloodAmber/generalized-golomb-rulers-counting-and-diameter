import Counting.LowerBounds.LayerSpanScale
import Counting.LowerBounds.LayerFloor

noncomputable section
namespace RulerInterval.Layers.Scale
open Finset Real Filter
open scoped Topology
variable {a b : ℝ} {N K : ℕ} {q : ℕ → ℝ}

def base (N : ℕ) (a b : ℝ) (K : ℕ) := center b K - N*radius a K
def width (N : ℕ) (a : ℝ) (K : ℕ) := 2*(N*radius a K)
def slack (K : ℕ) := 1/(log K)^3

lemma base_limit (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 < N) :
    Tendsto (fun K => (base N a b K:ℝ)/K) atTop (𝓝 1) := by
  have ht := (center_limit hb).sub ((coarse (radius_limit ha.le)).const_mul (N:ℝ))
  rw [mul_zero,sub_zero] at ht
  apply ht.congr'
  filter_upwards [geometry hn ha hb] with K h
  have he := h.2.1
  unfold base
  rw [Nat.cast_sub (by omega),Nat.cast_mul,sub_div,mul_div_assoc]

lemma width_limit (ha : 0 ≤ a) (N : ℕ) :
    Tendsto (fun K => (width N a K:ℝ)/unit 1 K) atTop (𝓝 (2*(N*a))) := by
  apply (((radius_limit ha).const_mul (N:ℝ)).const_mul 2).congr
  intro K
  unfold width
  push_cast
  simp only [mul_div_assoc]

lemma offset_limit (ha : 0 < a) (hb : 0 ≤ b) (hn : 0 < N) :
    Tendsto (fun K => ((base N a b K:ℝ)-2*width N a K)/K) atTop (𝓝 1) := by
  have ht := (base_limit ha hb hn).sub ((coarse (width_limit ha.le N)).const_mul 2)
  rw [mul_zero,sub_zero] at ht
  exact ht.congr fun K => by rw [sub_div,mul_div_assoc]

end RulerInterval.Layers.Scale
#print axioms RulerInterval.Layers.Scale.offset_limit
