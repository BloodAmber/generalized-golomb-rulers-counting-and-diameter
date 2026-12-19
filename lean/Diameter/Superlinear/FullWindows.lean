import Diameter.Superlinear.ShortWindows

open Greedy Adjacency
namespace Superlinear

def fullWindows (d : Nat) : List Nat → Nat
  | x::y::z::xs => score d (x::y::z::xs) + fullWindows d (y::z::xs)
  | _ => 0

theorem drop_last_pair (d : Nat) (g : List Nat) :
    windows d g ≤ fullWindows d g + 1 := by
  induction g with
  | nil => simp [windows,fullWindows]
  | cons x xs ih =>
    match xs with
    | [] => simp [windows,score,fullWindows]
    | [y] => simp [windows,score,fullWindows]; split <;> omega
    | y::z::ys =>
      rw [windows,fullWindows]
      omega

theorem count_full_windows {T d : Nat} (hd : T ≤ d) (hd' : d < 2*T)
    (g : List Nat) (hg : AdjOk T g) (hb : ∀ x ∈ g, x < T) :
    (segSums g).count d ≤ fullWindows d g + 1 := by
  rw [count_windows hd hd' g hg hb]
  exact drop_last_pair d g

end Superlinear
#print axioms Superlinear.count_full_windows
