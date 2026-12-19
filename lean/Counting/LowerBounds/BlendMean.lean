import Counting.LowerBounds.BlendTriples
import Counting.LowerBounds.BlendWindowTail

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

open Superlinear Greedy Adjacency
local notation "D" => letters k r
local notation "P" => prob k r

lemma point (f : ℕ → ℝ) (x d : ℕ) :
    (∑ y ∈ D, if x+y = d then f y else 0) =
      if x ≤ d ∧ d-x ∈ D then f (d-x) else 0 := by
  by_cases hx : x ≤ d
  · simp only [show ∀ y, x+y = d ↔ y = d-x by intro; omega,sum_ite_eq',hx,true_and]
  simp [hx,show ∀ y, x+y ≠ d by intro; omega]

lemma last_formula (h : Size k r) (hj : j ∈ D) (x d : ℕ) :
    lastMean k r d x j = (if x+j = d then 1 else 0) +
      (if x+j ≤ d ∧ d-(x+j) ∈ D then P j (d-(x+j)) else 0) := by
  simp only [lastMean,score,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib]
  rw [point (P j) (x+j) d]
  by_cases hx : x+j = d <;> simp [hx,stochastic h hj]

theorem mean_eq (h : Size k r) (d : ℕ) :
    (∑ x ∈ D, mass k r x * startMean k r d x) = pair k r d + triple k r d := by
  rw [pair,triple,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [startMean,mul_sum,← point (edge k r x) x d,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_assoc,flux h hx,last_formula h hj,part]
  simp only [mul_add,mul_ite,mul_one,mul_zero]

lemma prefix_score_eq (g : List ℕ) (ha : AdjOk (k+1) g) (hd : d < 2*(k+1)) :
    (prefixSums g).count d = (if g.head? = some d then 1 else 0) + score d g := by
  match g with
  | [] => simp [prefixSums,score]
  | [x] | [x,y] | [x,y,z] =>
    simp [prefixSums,score,List.count_cons,Nat.add_assoc,Nat.add_comm] <;>
      repeat' first | split | omega
  | x::y::z::w::xs =>
    have hxy : k+1 ≤ x+y := ha.1
    have hzw : k+1 ≤ z+w := ha.2.2.1
    have hz : d ∉ (((prefixSums (w::xs)).map (z+·)).map (y+·)).map (x+·) := by
      simp only [prefixSums,List.map_cons,List.mem_cons,List.mem_map]
      rintro (h|⟨_,⟨_,⟨_,⟨_,_,rfl⟩,rfl⟩,rfl⟩,rfl⟩) <;> omega
    rw [prefixSums,prefixSums,prefixSums]
    simp only [List.map_cons,List.count_cons,List.count_eq_zero_of_not_mem hz,
      score,beq_iff_eq,Nat.add_assoc,List.head?_cons,Option.some.injEq]
    repeat' first | split | omega

theorem hit_bound (g : List ℕ) (ha : AdjOk (k+1) g) (hd : d < 2*(k+1)) :
    (segSums g).count d ≤ g.count d + fullWindows d g + 1 := by
  have he : (segSums g).count d = g.count d + windows d g := by
    induction g with
    | nil => simp [segSums,windows]
    | cons x xs ih =>
      rw [segSums,List.count_append,prefix_score_eq _ ha hd,windows,
        ih (by cases xs with | nil => trivial | cons => exact ha.2)]
      simp only [List.count_cons,beq_iff_eq,List.head?_cons,Option.some.injEq]
      omega
  rw [he]
  have := drop_last_pair d g
  omega

end RulerInterval.Blend
#print axioms RulerInterval.Blend.mean_eq
#print axioms RulerInterval.Blend.hit_bound
