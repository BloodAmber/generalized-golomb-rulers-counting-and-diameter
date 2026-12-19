import Counting.LowerBounds.LayerShell

noncomputable section
namespace RulerInterval.Layers
open Finset Shannon
variable {T R N L : ℕ} {q : ℕ → ℝ}

local notation "B" => band T R N
local notation "W" => shell T R N q

lemma Tail.average (h : Tail N q) (f : ℕ → ℝ) :
    ∑ b ∈ B, W b * f b =
      f T + ∑ i ∈ range N, q i * ((f (T+(i+1)*R) - f (T+i*R)) +
        (f (T-(i+1)*R) - f (T-i*R))) := by
  rw [shell_sum,h.last,zero_mul,sub_zero]

lemma Tail.steps (h : Tail N q) {j x y : ℕ} (hj : j < N)
    (hx : T+j*R < x) (hx' : x ≤ T+(j+1)*R)
    (hy : T-(j+1)*R < y) (hy' : y ≤ T-j*R) :
    survival B W x = q j ∧ survival B W y = 1-q j := by
  have step (a : ℕ) : survival B W a =
      (if a ≤ T then (1:ℝ) else 0) + ∑ i ∈ range N, q i *
      (((if a ≤ T+(i+1)*R then (1:ℝ) else 0) - (if a ≤ T+i*R then 1 else 0)) +
       ((if a ≤ T-(i+1)*R then 1 else 0) - (if a ≤ T-i*R then 1 else 0))) := by
    simpa [survival,mul_ite] using h.average (T:=T) (R:=R) (fun b => if a ≤ b then 1 else 0)
  rw [step,step,if_neg (show ¬x ≤ T by omega),if_pos (show y ≤ T by omega)]
  have cases' (i : ℕ) (hne : i ≠ j) : (i+1)*R ≤ j*R ∨ (j+1)*R ≤ i*R := by
    rcases lt_or_gt_of_ne hne with hi|hi
    · exact Or.inl (Nat.mul_le_mul_right R hi)
    · exact Or.inr (Nat.mul_le_mul_right R hi)
  constructor
  all_goals
    rw [sum_eq_single_of_mem j (mem_range.mpr hj)]
    · simp [hx',hy',show ¬x ≤ T+j*R by omega,show ¬y ≤ T-(j+1)*R by omega,
        show ¬x ≤ T-j*R by omega,show ¬x ≤ T-(j+1)*R by omega,
        show y ≤ T+j*R by omega,show y ≤ T+(j+1)*R by omega] <;> ring
    · intro i _ hne
      have hi : i*R ≤ (i+1)*R := Nat.mul_le_mul_right R (Nat.le_succ i)
      rcases cases' i hne with ht|ht <;> (split_ifs <;> first | omega | ring1)

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Tail.steps
