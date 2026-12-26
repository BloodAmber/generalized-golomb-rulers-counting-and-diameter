import Counting.Complements.SteinTest
import Mathlib.Algebra.Order.BigOperators.Expect

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

variable {n : ℕ}
abbrev Shuffle (n : ℕ) := Equiv.Perm (Fin n)

def force (σ : Shuffle n) (x y : Fin n) := (swap x (σ.symm y)).trans σ

lemma swap_mean (x k : Fin n) (f : Shuffle n → ℝ) :
    (𝔼 σ, f σ) = 𝔼 σ, f ((swap x k).trans σ) := by
  let e : Shuffle n ≃ Shuffle n :=
    ⟨fun σ => (swap x k).trans σ,fun σ => (swap x k).trans σ,
      fun σ => by ext i; simp,fun σ => by ext i; simp⟩
  exact (Fintype.expect_equiv e _ f (fun _ => rfl)).symm

lemma force_mean (x : Fin n) (f : Fin n → Shuffle n → ℝ) :
    (𝔼 σ : Shuffle n, f (σ x) σ) =
      𝔼 y, 𝔼 σ : Shuffle n, f y (force σ x y) := by
  haveI : Nonempty (Fin n) := ⟨x⟩
  calc
    _ = 𝔼 k : Fin n, 𝔼 σ : Shuffle n, f (σ k) ((swap x k).trans σ) := by
      conv_lhs => rw [← Fintype.expect_const (ι:=Fin n) (𝔼 σ : Shuffle n, f (σ x) σ)]
      apply expect_congr rfl
      intro k _
      rw [swap_mean x k]
      simp
    _ = _ := by
      rw [expect_comm,expect_comm (f:=fun y σ => f y (force σ x y))]
      apply expect_congr rfl
      intro σ _
      apply Fintype.expect_equiv σ
      intro k
      simp [force]

lemma entry_mean (x : Fin n) (g : Fin n → ℝ) :
    (𝔼 σ : Shuffle n, g (σ x)) = 𝔼 y, g y := by
  simpa using force_mean x (fun y _ => g y)

lemma inverse_mean (y : Fin n) (g : Fin n → ℝ) :
    (𝔼 σ : Shuffle n, g (σ.symm y)) = 𝔼 x, g x := by
  let e : Shuffle n ≃ Shuffle n := ⟨fun σ => σ.symm,fun σ => σ.symm,fun _ => rfl,fun _ => rfl⟩
  exact (Fintype.expect_equiv e _ (fun σ => g (σ y)) (fun _ => rfl)).trans (entry_mean y g)

def score (A : Fin n → Fin n → ℕ) (σ : Shuffle n) := ∑ x, A x (σ x)

lemma exchange (A : Fin n → Fin n → ℕ) (σ : Shuffle n) (x y : Fin n) :
    score A (force σ x y) + A x (σ x) + A (σ.symm y) y =
    score A σ + A x y + A (σ.symm y) (σ x) := by
  classical
  let k := σ.symm y
  have hy : σ k = y := σ.apply_symm_apply _
  by_cases h : x = k
  · subst x
    simp [force,k,add_assoc]
  have he : ∀ f : Fin n → ℕ, (∑ i, f i) = f x + (f k + ∑ i ∈ (univ.erase x).erase k, f i) := by
    intro f
    rw [add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm h,mem_univ k⟩),add_sum_erase _ _ (mem_univ x)]
  have ht : ∑ i ∈ (univ.erase x).erase k, A i (force σ x y i) =
      ∑ i ∈ (univ.erase x).erase k, A i (σ i) := by
    apply sum_congr rfl
    intro i hi
    simp only [mem_erase] at hi
    rw [force,trans_apply,swap_apply_of_ne_of_ne hi.2.1 hi.1]
  unfold score
  rw [he,he (fun i => A i (σ i)),ht]
  simp only [force,trans_apply,swap_apply_left,apply_symm_apply,k,swap_apply_right]
  omega

end
end SlotMatch
#print axioms SlotMatch.force_mean
#print axioms SlotMatch.exchange
