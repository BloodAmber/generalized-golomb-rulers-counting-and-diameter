import Counting.Complements.FrontLaw

namespace ComplementPairs.Stage
open Adjacency Finset
noncomputable section

def sameView (R S : State) : Prop :=
  ∀ g k : Cost, (∀ a b, g a b = g b a) → (∀ a b, k a b = k b a) → R g k = S g k

lemma change_view {R S : State} (h : sameView R S) (T x a b : ℕ) :
    sameView (change T x R a b) (change T x S b a) := by
  intro g k hg hk
  unfold change
  rw [h g k hg hk,hg b a,hg b x,hg x a,hk b a,hk b x,hk x a]
  simp only [and_comm (a:=b ≠ 0) (b:=a ≠ 0)]
  split_ifs <;> ring

def respects (F : State → ℝ) := ∀ R S, sameView R S → F R = F S

lemma kernel_view {F : State → ℝ} (hf : respects F) (T x D : ℕ) :
    respects (kernel T x D F) := by
  intro R S h
  have symm (U : State) (a b : ℕ) : F (change T x U a b) = F (change T x U b a) :=
    hf _ _ (change_view (fun _ _ _ _ => rfl) T x a b)
  have eq : (fun a b => F (change T x R a b)) = (fun a b => F (change T x S a b)) := by
    funext a b
    exact (hf _ _ (change_view h _ _ _ _)).trans (symm S b a)
  unfold kernel
  rw [eq,h _ _ (symm S) (fun _ _ => rfl)]

lemma follow_view {F : State → ℝ} (hf : respects F) (T c : ℕ) (ord : List Item) :
    respects (follow T c ord F) := by
  induction ord generalizing F with
  | nil => exact hf
  | cons x xs ih =>
    rw [follow]
    split
    · exact ih (kernel_view hf _ _ _)
    exact hf

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.follow_view
