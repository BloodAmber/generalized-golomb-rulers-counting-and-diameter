import Counting.Complements.PieceExponent
import Counting.Complements.FrontExponent

open ComplementPairs.Stage

/-- From bandwidth eight on, retaining the early word strictly increases
the least uniform degree for joint tests. -/
theorem Pieces.strict_separation {h : ℕ} (hh : 8 ≤ h) :
    Pieces.rowDegree h < cutDegree h := by
  apply lt_of_le_of_lt (Pieces.row_degree h).2.2.2
  apply lt_of_lt_of_le _ (cut_degree h).2.2.1
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    change 3 * (n + 1 + 1) < n + n.choose 2
    omega

#print axioms Pieces.strict_separation
