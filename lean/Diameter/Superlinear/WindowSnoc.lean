import Diameter.Superlinear.FullWindows

namespace Superlinear

theorem fullWindows_snoc (d : Nat) (g : List Nat) (x y z : Nat) :
    fullWindows d (g ++ [x, y] ++ [z]) = fullWindows d (g ++ [x, y]) + score d [x, y, z] := by
  induction g with
  | nil =>
    simp [fullWindows]
  | cons a gs ih =>
    match gs with
    | [] =>
      simp [fullWindows, score]
    | [b] =>
      simp [fullWindows, score, Nat.add_assoc]
    | b :: c :: rest =>
      simp only [List.cons_append] at ih ⊢
      rw [fullWindows, fullWindows, ih]
      simp only [score, Nat.add_assoc]

def pending : List Nat → Option (Nat × Nat)
  | [] => none
  | [_] => none
  | [x, y] => some (x, y)
  | _ :: y :: z :: xs => pending (y :: z :: xs)

theorem pending_snoc (g : List Nat) (x y : Nat) :
    pending (g ++ [x, y]) = some (x, y) := by
  induction g with
  | nil => rfl
  | cons a gs ih =>
    match gs with
    | [] => rfl
    | [b] => rfl
    | b :: c :: rest =>
      simpa only [List.cons_append, pending] using ih

end Superlinear

#print axioms Superlinear.fullWindows_snoc
#print axioms Superlinear.pending_snoc
