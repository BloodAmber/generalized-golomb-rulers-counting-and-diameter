import Counting.Complements.MatchLayout

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open Adjacency Greedy ComplementPairs.Stage.Threshold
namespace Cut
variable {T i a b : ℕ} {A w : Word} {C : List Word}


abbrev Fee := ℕ → ℕ → ℕ

def trail (g : Fee) (x : ℕ) : Word → ℕ
  | [] => 0
  | y::ys => g x y + trail g y ys

def inside (g : Fee) : Word → ℕ
  | [] => 0
  | x::xs => trail g x xs

def rim (g : Fee) (a b : ℕ) : Word → ℕ
  | [] => g a b
  | x::xs => g a x + g ((x::xs).getLast (by simp)) b

lemma trail_gap (g : Fee) (a b : ℕ) (L w : Word) :
    trail g a (L ++ b::w) = inside g L + rim g a b L + trail g b w := by
  induction L generalizing a with
  | nil => simp [rim,inside,trail]
  | cons x L ih =>
    rw [List.cons_append,trail,ih x]
    cases L with
    | nil => simp [inside,rim,trail,add_assoc]
    | cons y L =>
      simp only [inside,rim,trail,List.getLast_cons_cons]
      omega

def fixed (g : Fee) (T i a : ℕ) : Word → ℕ
  | [] => 0
  | b::A => (if room T i a b then 0 else g a b) + fixed g T i b A

def ports (T i a : ℕ) : Word → List (ℕ × ℕ)
  | [] => []
  | b::A => if room T i a b then (a,b)::ports T i b A else ports T i b A

lemma ports_length (h : Layout T i a A C w) : (ports T i a A).length = C.length := by
  induction h with
  | nil => rfl
  | gap _ hr _ _ ih => simp [ports,hr,ih]
  | shut _ hr _ _ ih => simp [ports,hr,ih]

def Hit (T i : ℕ) (a b : ℕ) : Prop :=
  (a=i ∧ b=T+1-i) ∨ (b=i ∧ a=T+1-i)

def silent (T i : ℕ) (g : Fee) :=
  ∀ a b, i ≤ a → i ≤ b → (T < a+i ∨ T < b+i) → g a b = 0

lemma silent_rim {L : Word} {g : Fee} (hi : 2*i ≤ T) (hg : silent T i g)
    (hr : room T i a b) (hl : chunk T i L) : rim g a b L = 0 := by
  unfold room at hr
  cases L with
  | nil => exact hg _ _ (by omega) (by omega) (by omega)
  | cons x L =>
    have hx := (hl.1 x (by simp)).1
    have hy := (hl.1 _ (List.getLast_mem (show x::L ≠ [] by simp))).1
    rw [rim,hg a x (by omega) hx (by omega),hg _ b hy (by omega) (by omega),zero_add]

lemma charge (g : Fee) (hi : 2*i ≤ T) (hg : silent T i g)
    (h : Layout T i a A C w) :
    trail g a w = fixed g T i a A + (C.map (inside g)).sum := by
  induction h with
  | nil => simp [trail,fixed]
  | gap hb hr hl _ ih =>
    rw [trail_gap,silent_rim hi hg hr hl,ih,fixed,if_pos hr,List.map_cons,List.sum_cons]
    omega
  | shut hb hr _ _ ih =>
    rw [trail,ih,fixed,if_neg hr]
    omega

lemma same_charge {v : Word} {D : List Word} (g : Fee) (hi : 2*i ≤ T) (hg : silent T i g)
    (h : Layout T i a A C w) (h' : Layout T i a A D v) (p : D.Perm C) :
    trail g a v = trail g a w := by
  rw [charge g hi hg h,charge g hi hg h',(p.map _).sum_eq]

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.same_charge
#print axioms SlotMatch.Cut.ports_length
