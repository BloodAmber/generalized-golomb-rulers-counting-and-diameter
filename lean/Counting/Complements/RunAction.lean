import Counting.Complements.RunHigh

namespace ComplementPairs.Stage
noncomputable section

lemma high_action {i x R B : ℕ} (hx : x ≠ i) (hd : 0 < R+B) (F : Test) :
    highMean R B (fun r => step i x B (R+B) F 0 0 (B-r)) =
      highMean R (B+1) (fun r => F 0 0 (B+1-r)) := by
  rw [high_step hd]
  apply high_congr
  intro r _ hrB
  have h1 : B + 1 - r = B - r + 1 := by omega
  have h2 : B + 1 - (r + 1) = B - r := by omega
  have h3 : ((B - r : ℕ) : ℝ) = (B : ℝ) - r := Nat.cast_sub hrB
  simp only [step, act, hx, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
    zero_mul, mul_zero, one_mul, Nat.add_zero, Nat.sub_zero,
    show B - r + 1 + 1 - 1 = B - r + 1 by omega, h1, h2, h3]
  push_cast
  ring

lemma center_action {R B : ℕ} (hd : 0 < R+B) (F : Test) :
    highMean R B (fun r => middle B (R+B) F (B-r) (B-r) (B-r)) =
      highMean R (B+1) (fun r => F (B+1-r) (B+1-r) (B+1-r)) := by
  rw [high_step hd]
  apply high_congr
  intro r _ hrB
  have h1 : B + 1 - r = B - r + 1 := by omega
  have h2 : B + 1 - (r + 1) = B - r := by omega
  have h3 : ((B - r : ℕ) : ℝ) = (B : ℝ) - r := Nat.cast_sub hrB
  simp only [middle, h1, h2, h3]
  push_cast
  ring

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.high_action
#print axioms ComplementPairs.Stage.center_action
