import Counting.Complements.FrontFollow

namespace ComplementPairs.Stage
open Adjacency Finset
noncomputable section

/-- Discard the actual edge counts with an endpoint smaller than c.
The free-slot law is unchanged. -/
def restrictEdges (c : ℕ) (R : State) : State :=
  fun g k => R g (fun a b => if c ≤ a ∧ c ≤ b then k a b else 0)

lemma restrict_change (T c x a b : ℕ) (R : State) :
    restrictEdges c (change T x (restrictEdges c R) a b) =
    restrictEdges c (change T x R a b) := by
  funext g k
  simp +contextual [restrictEdges,change]

lemma follow_restrict (T c : ℕ) (ord : List Item) {F : State → ℝ}
    (hf : ∀ R, F (restrictEdges c R) = F R) (R : State) :
    follow T c ord F (restrictEdges c R) = follow T c ord F R := by
  induction ord generalizing F with
  | nil => exact hf R
  | cons x xs ih =>
    rw [follow]
    split
    · apply ih
      intro S
      have he (a b : ℕ) : F (change T x.1 (restrictEdges c S) a b) =
          F (change T x.1 S a b) := by
        rw [← hf (change _ _ _ _ _),restrict_change,hf]
      simp only [kernel,he]
      simp [restrictEdges]
    exact hf R

def tailRows (T c h : ℕ) (w : List ℕ) (j k : ℕ) :=
  if c ≤ j ∧ k ≤ h then row T w j k else 0

def readTail (T c h : ℕ) (R : State) (j k : ℕ) :=
  if c ≤ j ∧ k ≤ h then decode T (c-h) R j k else 0

lemma readTail_eq {T c h : ℕ} (hc : h < c) (hu : 2*c ≤ T) (w : List ℕ) :
    tailRows T c h w = readTail T c h (state T (c-h) w) := by
  funext j k
  unfold tailRows readTail
  rw [← right_project (by omega : 0 < c-h)]
  unfold rightRows
  split
  · rw [if_pos (by omega)]
  rfl

lemma read_restrict (T c h : ℕ) (R : State) :
    readTail T c h (restrictEdges c R) = readTail T c h R := by
  funext j k
  unfold readTail
  split
  next hrow =>
    unfold decode
    split
    · apply sum_congr rfl
      intro a _
      split
      next he =>
        unfold rowIndex at he
        have heq : (fun x y => if c ≤ x ∧ c ≤ y then atom a (T+k-a) x y else 0) =
            atom a (T+k-a) := by
          funext x y
          simp only [atom]
          split_ifs <;> first | rfl | exfalso; omega
        simp only [restrictEdges,heq]
      rfl
    rfl
  rfl

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.follow_restrict
#print axioms ComplementPairs.Stage.readTail_eq
#print axioms ComplementPairs.Stage.read_restrict
