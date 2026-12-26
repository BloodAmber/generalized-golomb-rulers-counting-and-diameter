import Counting.Complements.MatchCutoff

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open ComplementPairs.Stage.Threshold RulerInterval.Pairs


structure Flags where
  n : ℕ
  a : Fin n → Bool
  b : Fin n → Bool
  u : Fin n → Bool
  v : Fin n → Bool

def bit (b : Bool) : ℕ := if b then 1 else 0

namespace Flags
variable (F : Flags)

def board : Board where
  n := F.n
  A x y := bit (F.a x) * bit (F.u y) + bit (F.b x) * bit (F.v y)
  r x := bit (F.a x) + bit (F.b x)
  c y := bit (F.u y) + bit (F.v y)
  hr := by intro x y; unfold bit; split_ifs <;> decide
  hc := by intro x y; unfold bit; split_ifs <;> decide

def size {n : ℕ} (f : Fin n → Bool) : ℝ := ∑ x, (bit (f x):ℝ)
def both {n : ℕ} (f g : Fin n → Bool) : ℝ := ∑ x, (bit (f x):ℝ) * bit (g x)

theorem formulas :
    F.board.mean = (size F.a * size F.u + size F.b * size F.v) / F.n ∧
    F.board.crowd = (size F.a + size F.b + size F.u + size F.v) / F.n ∧
    F.board.overlap = 2 * both F.a F.b * both F.u F.v / F.n := by
  have he (x y : Fin F.n) :
      (F.board.A x y:ℝ) * |(F.board.A x y:ℝ)-1| =
      2 * ((bit (F.a x):ℝ)*bit (F.b x)) * ((bit (F.u y):ℝ)*bit (F.v y)) := by
    simp only [board,bit]
    split_ifs <;> norm_num
  constructor
  · simp only [Board.mean,Fintype.expect_eq_sum_div_card,board,Fintype.card_fin,Nat.cast_add,
      Nat.cast_mul,sum_add_distrib,← mul_sum,← sum_div,← sum_mul,size]
  constructor
  · simp only [Board.crowd,Fintype.expect_eq_sum_div_card,board,Fintype.card_fin,Nat.cast_add,
      sum_add_distrib,← add_div,size,add_assoc]
  · unfold Board.overlap
    simp only [Fintype.expect_eq_sum_div_card,he,← sum_div,← mul_sum,← sum_mul]
    simp only [board,Fintype.card_fin,both]
end Flags

end
end SlotMatch
#print axioms SlotMatch.Flags.formulas
