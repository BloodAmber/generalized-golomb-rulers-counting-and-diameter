import Counting.Complements.MatchLayout

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open Adjacency Greedy ComplementPairs.Stage.Threshold
namespace Cut
variable {T i a b : ℕ} {A w : Word} {C : List Word}


lemma prefix_eq {L R u v : Word} {x y : ℕ}
    (hl : ∀ z ∈ L, late T i z) (hr : ∀ z ∈ R, late T i z)
    (hx : ¬late T i x) (hy : ¬late T i y) (h : L ++ x::u = R ++ y::v) :
    L = R ∧ x = y ∧ u = v := by
  induction L generalizing R with
  | nil =>
    cases R with
    | nil => simpa using h
    | cons z R =>
      obtain ⟨rfl,_⟩ := List.cons.inj h
      exact (hx (hr _ (by simp))).elim
  | cons z L ih =>
    cases R with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj h
      exact (hy (hl _ (by simp))).elim
    | cons r R =>
      obtain ⟨rfl,he⟩ := List.cons.inj h
      obtain ⟨rfl,rfl,rfl⟩ := ih (fun t ht => hl t (by simp [ht]))
        (fun t ht => hr t (by simp [ht])) he
      simp

lemma parse_unique {B v : Word} {D : List Word} (h : Layout T i a A C w)
    (g : Layout T i a B D v) (e : w = v) : A = B ∧ C = D := by
  induction h generalizing B D v with
  | nil =>
    cases g with
    | nil => simp
    | gap => simp at e
    | shut => simp at e
  | @gap a b A L w C hb hr hl ht ih =>
    cases g with
    | nil => simp at e
    | gap hb' hr' hl' ht' =>
      obtain ⟨rfl,rfl,rfl⟩ := prefix_eq hl.1 hl'.1 hb hb' e
      obtain ⟨rfl,rfl⟩ := ih ht' rfl
      simp
    | shut hb' hr' _ ht' =>
      obtain ⟨_,rfl,_⟩ := prefix_eq (R:=[]) hl.1 (by simp) hb hb' e
      contradiction
  | @shut a b A w C hb hr hab ht ih =>
    cases g with
    | nil => simp at e
    | gap hb' hr' hl' ht' =>
      obtain ⟨_,rfl,_⟩ := prefix_eq (L:=[]) (by simp) hl'.1 hb hb' e
      contradiction
    | shut hb' hr' _ ht' =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      obtain ⟨rfl,rfl⟩ := ih ht' rfl
      simp

lemma write_unique {v : Word} (h : Layout T i a A C w)
    (g : Layout T i a A C v) : w = v := by
  induction h generalizing v with
  | nil => cases g; rfl
  | gap hb hr hl ht ih =>
    cases g with
    | gap _ _ _ ht' => rw [ih ht']
    | shut => contradiction
  | shut hb hr hab ht ih =>
    cases g with
    | gap => contradiction
    | shut _ _ _ ht' => rw [ih ht']

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.parse_unique
#print axioms SlotMatch.Cut.write_unique
