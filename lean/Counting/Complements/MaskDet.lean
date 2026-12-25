import Counting.Complements.MaskFactor
import Counting.Complements.MaskCuts

namespace Orientation
open Matrix Finset
noncomputable section

variable {V X Y : Type} [Fintype V] [DecidableEq V]

def separated (s : V → Bool) (r : V) (F : X → Y → ℝ) : Prop :=
  ∃ f : (V → Bool) → X → ℝ, ∃ g : (V → Bool) → Y → ℝ, ∀ x y,
    F x y = ∑ t ∈ cuts s r, f t x * g t y

theorem det_separated {s : V → Bool} {r : V} (hr : s r = false)
    (A : X → Matrix V V ℝ) (B : Y → Matrix V V ℝ)
    (hb : ∀ y j, j ≠ r → B y r j = 0) :
    separated s r (fun x y => (splice s (A x) (B y)).det) := by
  choose f g h using fun t => one_cut s t A B
  refine ⟨f,g,fun x y => ?_⟩
  dsimp only
  rw [det_split s]
  simp_rw [← h]
  symm
  apply sum_subset (subset_univ _)
  intro t _ ht
  by_contra hn
  exact ht (support_cut hr t _ (fun j hj => by simp [splice,hr,hb y j hj]) hn)

theorem separated.scale {s : V → Bool} {r : V} {F : X → Y → ℝ}
    (h : separated s r F) (a : X → ℝ) (b : Y → ℝ) :
    separated s r (fun x y => F x y * (a x * b y)) := by
  obtain ⟨f,g,h⟩ := h
  refine ⟨fun t x => f t x * a x,fun t y => g t y * b y,fun x y => ?_⟩
  dsimp only
  rw [h,sum_mul]
  apply sum_congr rfl
  intro t _
  ring

theorem separated.test [Fintype X] [Fintype Y] {s : V → Bool} {r : V}
    {F : X → Y → ℝ} (h : separated s r F) :
    ∃ f : (V → Bool) → X → ℝ, ∃ g : (V → Bool) → Y → ℝ,
      ∀ (u : X → ℝ) (v : Y → ℝ),
      (∑ x, ∑ y, F x y * (u x * v y)) =
        ∑ t ∈ cuts s r, (∑ x, f t x * u x) * ∑ y, g t y * v y := by
  obtain ⟨f,g,h⟩ := h
  refine ⟨f,g,fun u v => ?_⟩
  simp only [h,sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s:=cuts s r)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro y _
  ring

end
end Orientation
#print axioms Orientation.det_separated
#print axioms Orientation.separated.test
