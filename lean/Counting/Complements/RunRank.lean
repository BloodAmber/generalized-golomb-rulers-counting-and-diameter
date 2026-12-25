import Counting.Complements.RunLeft
import Counting.Complements.RunRight
import Counting.Complements.RunFormula

namespace ComplementPairs.Stage
open Polynomial Finset Adjacency
noncomputable section

def separated (R m k : ℕ) (u v : ℝ) :=
  hyper R m k u * hyper (R+m-k) k (m+1) v

theorem rank_two (R m n : ℕ) (u v : ℝ) :
    weighted R (m+1) (fun r => slotCoeff u v (R-r) r r (m+1-r) (n+1)) =
      separated R m (n+1) u v + u * separated R m n u v := by
  have h : transposed (marked R m u v) ((1+C (C u)*X)*kernelPoly R m u v) :=
    (linear_swap u).mul (((cross_swap 1 1 v).pow R).mul ((cross_swap u 1 (u*v)).pow m))
  rw [← marked_coeff,h,add_mul,one_mul,mul_right_comm (C (C u)) X,
    coeff_add,coeff_mul_X,coeff_C_mul,kernel_coeff,kernel_coeff,coeff_add,
    coeff_C_mul,coeff_C_mul,coeff_C_mul]
  rfl

theorem rank_value {T i : ℕ} {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·))
    (hn : 0 < (validWords T ws).length) (hi : 0 < i) (hl : 2*i < T)
    {m n : ℕ} (hb : ws.count (T-i) = m+1) (ha : ws.count i = n+1) (u v : ℝ) :
    let R := room T i ws
    value T i (mkOrder T ws) (fun p q _ => u^p*v^q) =
      (separated R m (n+1) u v + u * separated R m n u v) /
        ((R+m+1).choose (n+1):ℝ) / (R+m).choose (m+1) := by
  have h := run_value hs hn hi hl.le u v
  simp only [runPGF,hl.ne,↓reduceIte,ha,hb,highMean,← Nat.add_assoc,Nat.add_sub_cancel] at h
  dsimp only
  rw [h,← rank_two]
  simp only [weighted,sum_div,mul_div_assoc,← Nat.add_assoc]

theorem joint_rank_two {T i : ℕ} {ws : List ℕ} (hs : ws.Pairwise (· ≤ ·))
    (hp : ∀ y ∈ ws, 0 < y) (hn : 0 < (validWords T ws).length)
    (hi : 0 < i) (hl : 2*i < T)
    {m n : ℕ} (hb : ws.count (T-i) = m+1) (ha : ws.count i = n+1) (u v : ℝ) :
    let R := room T i ws
    avg (validWords T ws)
      (fun w => u ^ edges i (T-i) w * v ^ edges (T-i) i w) =
      (separated R m (n+1) u v + u * separated R m n u v) /
        ((R+m+1).choose (n+1):ℝ) / (R+m).choose (m+1) := by
  have hi' : ∀ j ∈ ({i} : Finset ℕ), 0 < j ∧ 2*j ≤ T := by
    simpa using And.intro hi hl.le
  dsimp only
  rw [← rank_value hs hn hi hl hb ha]
  simpa only [prod_singleton,pairTest] using
    evaluate hs hp hn hi' (fun _ p q => u^p*v^q)

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.rank_two
#print axioms ComplementPairs.Stage.rank_value
#print axioms ComplementPairs.Stage.joint_rank_two
