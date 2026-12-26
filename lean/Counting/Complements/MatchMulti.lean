import Counting.Complements.MatchRim
import Counting.Complements.MatchThird

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

variable {ι : Type} [Fintype ι]

def tax (B : Board) (C : Fin B.n → Fin B.n → ℕ) :=
  (∑ x, 𝔼 y, (B.A x y:ℝ) * C x y) +
    B.mean * ((𝔼 x, ((univ.sup (C x) : ℕ):ℝ)) +
      𝔼 y, ((univ.sup (fun x => C x y) : ℕ):ℝ))

lemma tax_le {α : Type} [DecidableEq α] (B : Board)
    (Z : Shuffle B.n → α) (C : ι → Fin B.n → Fin B.n → ℕ)
    (he : ∀ σ τ, (∀ j, score (C j) σ = score (C j) τ) → Z σ = Z τ) :
    B.influence Z ≤ ∑ j, tax B (C j) := by
  have h : B.influence Z ≤ ∑ j, B.influence (score (C j)) := by
    unfold Board.influence
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun j x =>
      𝔼 y, (B.A x y:ℝ) * B.touch (score (C j)) x y)]
    apply sum_le_sum
    intro x _
    rw [← expect_sum_comm]
    apply expect_le_expect
    intro y _
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold Board.touch
    rw [← expect_sum_comm]
    apply expect_le_expect
    intro σ _
    have hp (j : ι) (_ : j ∈ univ) :
        0 ≤ if score (C j) σ = score (C j) (force σ x y) then (0:ℝ) else 1 := by
      split <;> norm_num
    split
    · exact sum_nonneg hp
    next hn =>
      have hx : ¬∀ j, score (C j) σ = score (C j) (force σ x y) :=
        fun h => hn (he _ _ h)
      obtain ⟨j,hj⟩ := not_forall.mp hx
      simpa only [if_neg hj] using single_le_sum hp (mem_univ j)
  apply h.trans
  apply sum_le_sum
  intro j _
  exact B.influence_score (C j) (fun x => univ.sup (C j x)) (fun y => univ.sup (fun x => C j x y))
    (fun x y => le_sup (f:=C j x) (mem_univ y))
    (fun x y => le_sup (f:=fun x => C j x y) (mem_univ x)) _ (fun _ _ h => h)

def observed (g : ι → Fee) (w : Population K t) : History K × (ι → ℕ) :=
  (history w, fun j => trail (g j) (K+4) (w.val++[K+4]))

def crossCost (g : ι → Fee) (K t : ℕ) :=
  ∑ i ∈ cuts K, 𝔼 w : Population K t, ∑ j, tax (matrix i w) (rimMatrix (g j) i w)

theorem cross_bound (g : ι → Fee) :
    sensitivity (observed (K:=K) (t:=t) g) ≤ crossCost g K t := by
  apply sum_le_sum
  intro i hi
  rw [cuts,mem_Icc] at hi
  have hu : 2*i ≤ K+2 := by omega
  apply expect_le_expect
  intro w _
  apply tax_le (matrix i w) _ (fun j => rimMatrix (g j) i w)
  intro σ τ hs
  apply Prod.ext
  · have hfirst (p : Shuffle (matrix i w).n) : (watch (observed g) i w p).1 = history w := by
      rw [← watch_history i w p]
      simp [watch,hu,observed]
    rw [hfirst,hfirst]
  · funext j
    have f (p : Shuffle (matrix i w).n) :
        (watch (observed g) i w p).2 j =
          core (g j) i w + score (rimMatrix (g j) i w) p := by
      rw [← watch_trail hu]
      simp [watch,hu,observed]
    rw [f,f,hs]
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.tax_le
#print axioms SlotMatch.Cut.cross_bound
