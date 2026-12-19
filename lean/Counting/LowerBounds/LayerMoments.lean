import Counting.LowerBounds.LayerSteps

noncomputable section
namespace RulerInterval.Layers
open Finset Shannon
variable {T R N L : ℕ} {q : ℕ → ℝ}

local notation "B" => band T R N
local notation "W" => shell T R N q

def spread (N : ℕ) (q : ℕ → ℝ) := ∑ i ∈ range N, (2*(i:ℝ)+1)*q i

theorem Tail.inventory_eq (h : Tail N q) (ht : N*R ≤ T) :
    inventory L B W = (T:ℝ)*(T+1)/2 + R^2*spread N q - L*((L:ℝ)-1) := by
  unfold inventory
  rw [h.average,spread,mul_sum]
  congr 1
  congr 1
  apply sum_congr rfl
  intro i hi
  have ha : (i+1)*R ≤ T := le_trans (Nat.mul_le_mul_right R (mem_range.mp hi)) ht
  have hb : i*R ≤ T := le_trans (Nat.mul_le_mul_right R (Nat.le_succ i)) ha
  rw [Nat.cast_sub ha,Nat.cast_sub hb]
  push_cast
  ring

theorem Tail.span_eq (h : Tail N q) (ht : N*R ≤ T) :
    ∑ b ∈ B, W b * Blend.moment b =
      Blend.moment T + (2*(T:ℝ)+1)*R^2*spread N q := by
  rw [h.average,spread,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have ha : (i+1)*R ≤ T := le_trans (Nat.mul_le_mul_right R (mem_range.mp hi)) ht
  have hb : i*R ≤ T := le_trans (Nat.mul_le_mul_right R (Nat.le_succ i)) ha
  unfold Blend.moment
  rw [Nat.cast_sub ha,Nat.cast_sub hb]
  push_cast
  ring

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Tail.inventory_eq
#print axioms RulerInterval.Layers.Tail.span_eq
