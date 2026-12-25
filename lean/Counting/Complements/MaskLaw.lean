import Counting.Complements.MaskPath
import Mathlib.Data.Matrix.Rank
import Counting.Complements.MaskDet

namespace Orientation
open Finset
noncomputable section
variable {V X Y : Type} [Fintype V] [DecidableEq V]

def assemble (s : V → Bool) (A B : Table V) : Table V :=
  fun i => if s i then A i else B i

lemma normalized_assemble (s : V → Bool) (r : V) (A B : Table V) :
    normalized r (assemble s A B) = splice s (normalized r A) (normalized r B) := by
  ext i j
  cases hi : s i <;> simp [normalized,assemble,splice,hi]

variable {s : V → Bool} {r : V} (hr : s r = false)
  (A : X → Table V) (B : Y → Table V)
  (h : ∀ x y, Admissible r (assemble s (A x) (B y)))

include hr h in
theorem trace_separated :
    separated s r (fun x y => (Nat.card (inventory r (assemble s (A x) (B y))) : ℝ)) := by
  have he (x : X) (y : Y) := inventory_det _ (h x y)
  simp_rw [he,normalized_assemble]
  exact det_separated hr (fun x => normalized r (A x)) (fun y => normalized r (B y))
    (fun y j hj => by simp [normalized,row,LastExit.BalancedDigraph.unitRow,Ne.symm hj])

include hr h in
theorem joint_tests [Fintype X] [Fintype Y] :
    (cuts s r).card ≤ (Fintype.card V - 1).choose (chosen s).card ∧
    ∃ f : (V → Bool) → X → ℝ, ∃ g : (V → Bool) → Y → ℝ,
      ∀ (u : X → ℝ) (v : Y → ℝ),
      (∑ x, ∑ y, (Nat.card (inventory r (assemble s (A x) (B y))) : ℝ) * (u x * v y)) =
        ∑ t ∈ cuts s r, (∑ x, f t x * u x) * ∑ y, g t y * v y :=
  ⟨cuts_card s r,(trace_separated hr A B h).test⟩

include hr h in
theorem inventory_rank [Fintype X] [Fintype Y] :
    (Matrix.of fun x y => (Nat.card (inventory r (assemble s (A x) (B y))) : ℝ)).rank ≤
      (Fintype.card V - 1).choose (chosen s).card := by
  obtain ⟨f,g,hfg⟩ := trace_separated hr A B h
  dsimp only at hfg
  let P : Matrix X (cuts s r) ℝ := Matrix.of fun x t => f t.val x
  let Q : Matrix (cuts s r) Y ℝ := Matrix.of fun t y => g t.val y
  have hp : (Matrix.of fun x y => (Nat.card (inventory r (assemble s (A x) (B y))) : ℝ)) =
      P * Q := by
    ext x y
    rw [Matrix.of_apply,hfg,Matrix.mul_apply]
    exact Finset.sum_subtype (cuts s r) (fun _ => Iff.rfl) (fun t => f t x * g t y)
  rw [hp]
  refine (Matrix.rank_mul_le_left P Q).trans (P.rank_le_card_width.trans ?_)
  simpa using cuts_card s r

end
end Orientation
#print axioms Orientation.trace_separated
#print axioms Orientation.joint_tests
#print axioms Orientation.inventory_rank
