import Foundations.Adjacency
import Foundations.Greedy

namespace Superlinear
open Greedy Adjacency

def score (d : Nat) : List Nat → Nat
  | x :: y :: z :: _ => (if x+y = d then 1 else 0) + (if x+y+z = d then 1 else 0)
  | [x,y] => if x+y = d then 1 else 0
  | _ => 0

def windows (d : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => score d (x::xs) + windows d xs

theorem score_le_one (d : Nat) (g : List Nat) (hp : ∀ x ∈ g, 0 < x) :
    score d g ≤ 1 := by
  match g with
  | [] | [_] => simp [score]
  | [x,y] => simp only [score]; split <;> omega
  | x::y::z::_ =>
    have := hp z (by simp)
    simp only [score]
    split <;> split <;> omega

theorem prefix_score {T d : Nat} (hd : T ≤ d) (hd' : d < 2*T)
    (g : List Nat) (hg : AdjOk T g) (hb : ∀ x ∈ g, x < T) :
    (prefixSums g).count d = score d g := by
  match g with
  | [] => rfl
  | [x] | [x,y] | [x,y,z] =>
    have hx := hb x (by simp)
    simp [prefixSums,score,List.count_cons,show x ≠ d by omega, Nat.add_assoc,
      Nat.add_comm] <;> (repeat' first | split | omega)
  | x::y::z::w::xs =>
    have hx := hb x (by simp)
    have hxy : T ≤ x+y := hg.1
    have hzw : T ≤ z+w := hg.2.2.1
    have hz : d ∉ (((prefixSums (w::xs)).map (z+·)).map (y+·)).map (x+·) := by
      simp only [prefixSums,List.map_cons,List.mem_cons,List.mem_map]
      rintro (h|⟨_,⟨_,⟨_,⟨_,_,rfl⟩,rfl⟩,rfl⟩,rfl⟩) <;> omega
    rw [prefixSums,prefixSums,prefixSums]
    simp only [List.map_cons,List.count_cons,List.count_eq_zero_of_not_mem hz,
      score,beq_iff_eq,Nat.add_assoc]
    repeat' first | split | omega

theorem count_windows {T d : Nat} (hd : T ≤ d) (hd' : d < 2*T)
    (g : List Nat) (hg : AdjOk T g) (hb : ∀ x ∈ g, x < T) :
    (segSums g).count d = windows d g := by
  induction g with
  | nil => rfl
  | cons x xs ih =>
    rw [segSums,List.count_append,prefix_score hd hd' _ hg hb,windows,
      ih (by cases xs with | nil => trivial | cons => exact hg.2)
        (fun y hy => hb y (by simp [hy]))]

end Superlinear
#print axioms Superlinear.count_windows
#print axioms Superlinear.score_le_one
