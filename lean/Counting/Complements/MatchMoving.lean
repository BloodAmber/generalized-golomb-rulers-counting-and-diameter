import Counting.Complements.MatchThirdRate

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open ComplementPairs.Stage.Threshold RulerInterval.Pairs Real
variable {α : Type} [DecidableEq α]

variable {Ω ι : Type} [Fintype Ω]

def moving (W X : Ω → ℕ) (Z : Ω → α) (B : Ω → Board)
    (R : ∀ w, Shuffle (B w).n → α × ℕ) :=
  ∀ H : α → ℕ → ℕ → ℝ, (𝔼 w, H (Z w) (X w) (W w)) =
    𝔼 w, 𝔼 σ, H (R w σ).1 (score (B w).A σ) ((R w σ).2 + score (B w).A σ)

lemma moving_step {W X : Ω → ℕ} {Z : Ω → α} {B : Ω → Board}
    {R : ∀ w, Shuffle (B w).n → α × ℕ} (he : moving W X Z B R)
    (u : ℝ) {m : ℝ} (hm : 1 ≤ m) (f : α → ℕ → ℝ)
    (hd : ∀ z k, |f z (k+1)-f z k| ≤ 2/m) (hf : ∀ z k, |f z k| ≤ 7/√m) :
    |𝔼 w, (u * f (Z w) (W w+1) - X w * f (Z w) (W w))| ≤
      𝔼 w, (localError (B w) u m + (B w).influence (R w) * (2*(7/√m))) := by
  have hx (w : Ω) : X w ≤ W w := by
    by_contra! hn
    let H := fun (_ : α) (x y : ℕ) => if y < x then (1:ℝ) else 0
    have hz := he H
    simp [H] at hz
    have hp : 0 < 𝔼 v, H (Z v) (X v) (W v) := by
      rw [Fintype.expect_eq_sum_div_card]
      letI : Nonempty Ω := ⟨w⟩
      apply div_pos _ (by positivity)
      exact sum_pos' (fun _ _ => by unfold H; split <;> norm_num)
        ⟨w,mem_univ _,by simp [H, hn]⟩
    exact hp.ne' hz
  let Y := fun w => (Z w,W w-X w)
  have hy : observes X X Y B R := by
    intro H
    have h := he (fun z x y => H (z,y-x) x x)
    simpa only [Y,Nat.add_sub_cancel,Nat.sub_self,zero_add,Prod.mk.eta] using h
  let g := fun z : α × ℕ => fun k => f z.1 (z.2+k)
  have hg (z) (k) : |g z (k+1) - g z k| ≤ 2/m := by
    unfold g
    rw [← Nat.add_assoc]
    exact hd _ _
  simpa only [g,Y,← Nat.add_assoc,Nat.sub_add_cancel (hx _)] using
    observed_step hy u hm g hg (fun _ _ => hf _ _)

theorem moving_compare (S : Finset ι) (X : ι → Ω → ℕ) (W shift : Ω → ℕ)
    (B : ι → Ω → Board) (u : ι → ℝ) (Z : Ω → α)
    (R : ∀ i w, Shuffle (B i w).n → α × ℕ)
    (C : ∀ i w, Fin (B i w).n → Fin (B i w).n → ℕ)
    (hW : ∀ w, W w = shift w + ∑ i ∈ S, X i w)
    (he : ∀ i ∈ S, moving W (X i) Z (B i) (R i))
    (hc : ∀ i ∈ S, ∀ w σ τ, score (C i w) σ = score (C i w) τ → R i w σ = R i w τ)
    {m : ℝ} (hm : 1 ≤ m) (hu : ∑ i ∈ S, u i = m)
    {h : α → ℕ → ℝ} {a : α → ℝ} (hh : ∀ z j, 0 ≤ h z j ∧ h z j ≤ 1)
    (ha : ∀ z, HasSum (fun k => h z k * poisson m k) (a z)) :
    |(𝔼 w, h (Z w) (W w)) - 𝔼 w, a (Z w)| ≤
      (∑ i ∈ S, 𝔼 w, (localError (B i w) (u i) m +
        Cut.tax (B i w) (C i w) * (2*(7/√m)))) + (𝔼 w, (shift w:ℝ)) * (7/√m) := by
  refine compare_steps S X W shift (fun i => 𝔼 w, (localError (B i w) (u i) m +
    Cut.tax (B i w) (C i w) * (2*(7/√m)))) u Z hW hm hu ?_ hh ha
  intro i hi f hd hf
  refine (moving_step (he i hi) _ hm f hd hf).trans (expect_le_expect fun w _ => ?_)
  have hp : 0 < m := by linarith
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simpa only [Fintype.sum_unique] using
    Cut.tax_le (B i w) (R i w) (fun _ : Unit => C i w)
      (fun σ τ h => hc i hi w σ τ (h ()))

end
end SlotMatch
#print axioms SlotMatch.moving_step
#print axioms SlotMatch.moving_compare
