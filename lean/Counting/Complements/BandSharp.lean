import Counting.Complements.BandLow
import Counting.Complements.BandFour

namespace ComplementPairs.Stage
open Adjacency

theorem boundary_law {T h : ℕ} (hh : 0 < h) (ht : 2*h+6 ≤ T) (f : ℕ → ℕ → ℝ) :
    avg (validWords T [2,h+2,T-2,2*T]) (fun w => f (row T w 2 0) (row T w (h+2) h)) =
      (f 0 1 + f 1 0 + f 1 1) / 3 := by
  have ha (w : List ℕ) := row_low (T:=T) (j:=2) (k:=0) (by omega) (by omega) (by omega) w
  have hb (w : List ℕ) := row_low (T:=T) (j:=h+2) (k:=h) (by omega) (by omega) (by omega) w
  simp only [ha,hb,Nat.add_zero,show T+h-(h+2) = T-2 by omega]
  exact four_mean (by omega) (by omega) (by omega) (by omega) f

theorem boundary_covariance {T h : ℕ} (hh : 0 < h) (ht : 2*h+6 ≤ T) :
    let W := validWords T [2,h+2,T-2,2*T]
    0 < W.length ∧
    avg W (fun w => (row T w 2 0:ℝ) * row T w (h+2) h) -
    avg W (fun w => (row T w 2 0:ℝ)) * avg W (fun w => (row T w (h+2) h:ℝ)) = -1/9 := by
  intro W
  constructor
  · have hs : [2,h+2,T-2,2*T].Pairwise (· ≤ ·) := by simp; omega
    have hm : [2,T-2,h+2,2*T] ∈ W := by
      refine (mem_validWords_iff T hs _).mpr ⟨(List.Perm.swap _ _ _).cons _,?_⟩
      simp [AdjOk]; omega
    exact List.length_pos_of_mem hm
  · unfold W
    rw [boundary_law hh ht (fun x y => (x:ℝ)*y),boundary_law hh ht (fun x _ => (x:ℝ)),
      boundary_law hh ht (fun _ y => (y:ℝ))]
    norm_num

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.boundary_law
#print axioms ComplementPairs.Stage.boundary_covariance
