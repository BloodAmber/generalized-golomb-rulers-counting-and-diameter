import Counting.LowerBounds.LayerTotals

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}
variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w
open Shannon
variable {i j : ℕ}
local notation "T" => Ioc k (k+s)
local notation "R" => Icc (s+1) (k-s)

open Real

def inventory (L : ℕ) (B : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ b ∈ B, w b * ((b:ℝ)*(b+1)/2)) - L*((L:ℝ)-1)

local notation "A" => mixingCost k s w
local notation "Z" => inventory L B w

/-- Only one-dimensional sums of the threshold weights occur in this lower bound. -/
theorem Profile.variational (h : Profile k s L B w) {n m K : ℕ}
    (hk : k ≤ K) (hu : K ≤ k+s)
    {c η : ℝ} (hc : 1/2 ≤ c) {f : ℕ → ℕ}
    (hf : ∀ i, f i ≤ 2*i) (hc' : ∀ i ∈ J, c*i < ((f i+1:ℕ):ℝ)) (he : 0 < η)
    (hs : ∀ a ∈ Ioc k n, (1+η)*c*(min a (4*k):ℕ)+1 < ((f a+1:ℕ):ℝ))
    (hspan : c*(∑ b ∈ B, w b * moment b) < n)
    (hlow : 1 ≤ η*(w (k+s)*L))
    (hz : 2*η*A < Z)
    (hbudget : (m:ℝ) + (2*c+4)*η*A ≤ c*Z) :
    (m:ℝ) * (Z*log K - ((K:ℝ)*(K+1)/4 + 8*(s:ℝ)^2) +
      ((k:ℝ)-2*s)*gain k s B w) ≤ Z *
      (log (countFor f n m) + 1 +
       ((J).card * exp (-(log (1+η)*η*(w (k+s)*L))) +
        n*exp (-(((1+η)*log (1+η)-η)*(c*k)/2)))*(m*log (k+s:ℕ))) := by
  have hZ : (∑ i ∈ J, M i) = Z := h.total_mass
  rw [← hZ] at hz hbudget ⊢
  exact (mul_le_mul_of_nonneg_left (h.gain_bound hk hu) (Nat.cast_nonneg m)).trans
    (h.finite hc hf hc' he hs ((mul_le_mul_of_nonneg_left h.span (by linarith : 0 ≤ c)).trans_lt
      hspan) hlow hz hbudget)

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.variational
