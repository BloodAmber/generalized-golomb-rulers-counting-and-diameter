import Counting.Complements.MatchSecond
import Counting.Complements.MatchMarks

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open Adjacency Greedy ComplementPairs.Stage.Threshold
namespace Cut
variable {T i a b : ℕ} {A w : Word} {C : List Word}

open ComplementPairs.Stage

def hit (d : ℕ) : Fee := fun x y => if x+y=d then 1 else 0

def rest (T i : ℕ) : Fee := fun x y => hit (T+1) x y - contact T i x y

lemma split_trail (hi : 2*i ≤ T) (a : ℕ) (w : Word) :
    trail (hit (T+1)) a w = trail (rest T i) a w + trail (contact T i) a w := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    simp only [trail,ih b]
    unfold rest hit contact
    split_ifs <;> omega

lemma padded (g : Fee) (hl : ∀ y, g (T+2) y = 0) (hr : ∀ x, g x (T+2) = 0)
    (w : Word) : trail g (T+2) (w++[T+2]) = inside g w := by
  rw [trail_gap]
  cases w <;> simp [rim,hl,hr,trail]

lemma hit_count {d : ℕ} (hd : d ≤ T+1) (w : Word) :
    trail (hit d) (T+2) (w++[T+2]) = doubles d w := by
  rw [padded _ (fun y => by unfold hit; split <;> omega)
    (fun x => by unfold hit; split <;> omega)]
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b l =>
      rw [inside,trail,doubles]
      exact congrArg (_ + ·) ih

lemma contact_count (hi : 2*i ≤ T) (w : Word) :
    trail (contact T i) (T+2) (w++[T+2]) = boundary T i w := by
  rw [padded _ (fun y => by unfold contact; split_ifs <;> omega)
    (fun x => by unfold contact; split_ifs <;> omega)]
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b l =>
      simp only [inside,trail,boundary,edges,contact] at ih ⊢
      split_ifs <;> omega

lemma preserved {v : Word} {D : List Word} (hi : 2*i ≤ T)
    (h : Layout T i (T+2) A C (w++[T+2]))
    (g : Layout T i (T+2) A D (v++[T+2])) (p : D.Perm C) :
    doubles T v = doubles T w ∧
    doubles (T+1) v = doubles (T+1) w - boundary T i w + boundary T i v := by
  have e := same_charge (hit T) hi (by
    intro x y hx hy hz
    unfold hit
    split <;> omega) h g p
  rw [hit_count (by omega), hit_count (by omega)] at e
  refine ⟨e, ?_⟩
  have r := same_charge (rest T i) hi (by
    intro x y hx hy hz
    unfold rest hit contact
    split_ifs <;> omega) h g p
  rw [← hit_count (le_refl (T+1)) v, ← hit_count (le_refl (T+1)) w,
    split_trail hi, split_trail hi, r, contact_count hi, contact_count hi]
  omega
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.preserved
