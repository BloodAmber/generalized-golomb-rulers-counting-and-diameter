import Counting.LowerBounds.LayerVariational

noncomputable section
namespace RulerInterval.Layers
open Finset Shannon
variable {T R N L : ℕ} {q : ℕ → ℝ}

structure Tail (N : ℕ) (q : ℕ → ℝ) : Prop where
  half : 2*q 0 ≤ 1
  mono : ∀ i < N, q (i+1) ≤ q i
  last : q N = 0
  pos : ∀ i < N, 0 < q i

def band (T R N : ℕ) := Icc (T-N*R) (T+N*R)

def shell (T R N : ℕ) (q : ℕ → ℝ) (b : ℕ) :=
  (if T = b then 1-2*q 0 else 0) + ∑ i ∈ range N,
    ((if T+(i+1)*R = b then q i-q (i+1) else 0) +
     (if T-(i+1)*R = b then q i-q (i+1) else 0))

lemma shell_sum (f : ℕ → ℝ) :
    ∑ b ∈ band T R N, shell T R N q b * f b =
      f T + ∑ i ∈ range N, q i * ((f (T+(i+1)*R) - f (T+i*R)) +
        (f (T-(i+1)*R) - f (T-i*R))) -
      q N * (f (T+N*R) + f (T-N*R)) := by
  have point (a : ℕ) (ha : a ∈ band T R N) (v : ℝ) :
      ∑ b ∈ band T R N, (if a = b then v else 0)*f b = v*f a := by
    simp [ite_mul,ha]
  have ht : T ∈ band T R N := mem_Icc.mpr ⟨by omega, by omega⟩
  simp only [shell,add_mul (_ : ℝ),sum_mul,sum_add_distrib]
  rw [point T ht, sum_comm, sum_comm (s := band T R N)]
  have step (i : ℕ) (hi : i ∈ range N) :
      T+(i+1)*R ∈ band T R N ∧ T-(i+1)*R ∈ band T R N := by
    have : (i+1)*R ≤ N*R := Nat.mul_le_mul_right R (mem_range.mp hi : i+1 ≤ N)
    simp only [band,mem_Icc]
    omega
  rw [sum_congr rfl (fun i hi => point _ (step i hi).1 (q i-q (i+1))),
      sum_congr rfl (fun i hi => point _ (step i hi).2 (q i-q (i+1)))]
  clear step ht point
  induction N with
  | zero => simp; ring
  | succ n ih => rw [sum_range_succ,sum_range_succ,sum_range_succ]; linarith

end RulerInterval.Layers
#print axioms RulerInterval.Layers.shell_sum
