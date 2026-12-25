import Foundations.Adjacency
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace Orientation.Example
open Adjacency Matrix

def hits (up : Bool) (d : ℕ) : List ℕ → ℕ
  | [] | [_] => 0
  | a::b::xs => (if a+b=d ∧ decide (a<b) = up then 1 else 0) + hits up d (b::xs)

def stat (up : Bool) (w : List ℕ) := (hits up 10 w, hits up 11 w)

def stock := validWords 10 [2,3,7,8,12]

def key : Fin 4 → ℕ × ℕ := ![(0,0),(0,1),(1,0),(2,0)]

def histogram : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j =>
  ((stock.filter (fun w => stat true w == key i && stat false w == key j)).length : ℤ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem entries : stock.length = 36 ∧ histogram =
    !![0,2,4,2;2,0,4,2;4,4,8,0;2,2,0,0] := by
  have ho : mkOrder 10 [2,3,7,8,12] = [(3,1),(7,2),(2,0),(8,3),(12,4)] := by
    norm_num [mkOrder,List.zipIdx_cons,List.filter_cons,mergeOrder]
  unfold histogram stock validWords validPerms
  rw [ho]
  constructor
  · decide +kernel
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem determinant : histogram.det = 128 := by
  rw [entries.2,Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Matrix.det_fin_three]
  decide +kernel

end Orientation.Example
#print axioms Orientation.Example.entries
#print axioms Orientation.Example.determinant
