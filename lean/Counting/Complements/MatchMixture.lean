import Counting.Complements.MatchFlags

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open ComplementPairs.Stage.Threshold RulerInterval.Pairs

/-- Physical positions can be relabelled using the whole preceding history. -/
structure OrderRule (X : Type) where
  label : (B : Board) → X → Shuffle B.n
  next : (B : Board) → X → Shuffle B.n → X

variable {X : Type}

def sequential (R : OrderRule X) : List Board → X → (ℕ → ℝ) → ℝ
  | [], _, f => f 0
  | B::Bs, x, f => 𝔼 σ : Shuffle B.n, sequential R Bs (R.next B x σ)
      (fun k => f ((∑ i, B.A (R.label B x i) (σ i)) + k))

theorem relabel (R : OrderRule X) (Bs : List Board) (x : X) (f : ℕ → ℝ) :
    sequential R Bs x f = law Bs f := by
  induction Bs generalizing x f with
  | nil => rfl
  | cons B Bs ih =>
    let p := R.label B x
    let e : Shuffle B.n ≃ Shuffle B.n :=
      ⟨fun σ => p.symm.trans σ,fun σ => p.trans σ,
       fun σ => by ext i; simp,fun σ => by ext i; simp⟩
    rw [sequential,law]
    refine Fintype.expect_equiv e _ _ fun σ => ?_
    have he : (∑ i, B.A (R.label B x i) (σ i)) = score B.A (e σ) := by
      refine Fintype.sum_equiv p _ _ fun i => ?_
      change B.A (p i) (σ i) = B.A (p i) (σ (p.symm (p i)))
      rw [symm_apply_apply]
    rw [ih,he]

structure Record where
  boards : List Board
  shift : ℕ

def Record.pass (r : Record) (b : ℕ) :=
  law r.boards (fun k => if r.shift+k ≤ b then 1 else 0)

theorem mixture {ι : Type} (S : Finset ι) (p : ι → ℝ) (r : ι → Record)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hn : ∑ i ∈ S, p i = 1) (b : ℕ) {m : ℝ} (hm : 1 ≤ m) :
    |(∑ i ∈ S, p i * (r i).pass b) - ∑ j ∈ range (b+1), poisson m j| ≤
    ∑ i ∈ S, p i * error (r i).boards (r i).shift m := by
  let a := ∑ j ∈ range (b+1), poisson m j
  have ha : (∑ i ∈ S, p i*a) = a := by rw [← sum_mul,hn,one_mul]
  change |(∑ i ∈ S, p i * (r i).pass b) - a| ≤ _
  rw [← ha,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,abs_mul,abs_of_nonneg (hp i hi)]
  exact mul_le_mul_of_nonneg_left (cutoff _ _ _ hm) (hp i hi)

end
end SlotMatch
#print axioms SlotMatch.relabel
#print axioms SlotMatch.mixture
