import Counting.Complements.MatchPath

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open Adjacency Greedy ComplementPairs.Stage.Threshold
namespace Cut
variable {T i a b : ℕ} {A w : Word} {C : List Word}


def contact (T i : ℕ) : Fee := fun x y =>
  (if x=i ∧ y=T+1-i then 1 else 0) + if y=i ∧ x=T+1-i then 1 else 0

def mark (T i : ℕ) (ab : ℕ × ℕ) (L : Word) :=
  bit (decide (ab.1 = T+1-i))*bit (decide (L.head? = some i)) +
  bit (decide (ab.2 = T+1-i))*bit (decide (L.getLast? = some i))

lemma inside_zero {L : Word} (hl : ∀ x ∈ L, late T i x) :
    inside (contact T i) L = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases L with
    | nil => rfl
    | cons y ys =>
      have hx := hl x (by simp)
      have hy := hl y (by simp)
      have e : contact T i x y = 0 := by
        unfold late at hx hy
        unfold contact
        split_ifs <;> omega
      rw [inside,trail,e,zero_add]
      exact ih (fun v hv => hl v (by simp [hv]))

lemma rim_mark (hi : 2*i ≤ T) (hr : room T i a b) (L : Word) :
    rim (contact T i) a b L = mark T i (a,b) L := by
  unfold room at hr
  have ha : a ≠ i := by omega
  have hb : b ≠ i := by omega
  cases L with
  | nil => simp [rim,contact,mark,bit,ha,hb]
  | cons x L =>
    simp only [rim,contact,mark,bit,List.head?_cons,
      List.getLast?_eq_getLast (show x::L ≠ [] by simp),Option.some.injEq,decide_eq_true_eq,
      ha,hb,false_and,if_false,zero_add,add_zero]
    split_ifs <;> simp_all

lemma contacts (hi : 2*i ≤ T) (ha : ¬late T i a) (h : Layout T i a A C w) :
    trail (contact T i) a w = (List.zipWith (mark T i) (ports T i a A) C).sum := by
  induction h with
  | nil => rfl
  | gap hb hr hl ht ih =>
    rw [trail_gap,inside_zero hl.1,rim_mark hi hr,ih hb,ports,if_pos hr]
    simp
  | @shut a b A w C hb hr _ _ ih =>
    have he : contact T i a b = 0 := by
      unfold late at ha hb
      unfold contact
      split_ifs <;> omega
    rw [trail,he,zero_add,ports,if_neg hr,ih hb]

def flags (T i : ℕ) (R : List (ℕ × ℕ)) (C : List Word) (he : R.length = C.length) : Flags where
  n := C.length
  a j := decide ((R.get (Fin.cast he.symm j)).1 = T+1-i)
  b j := decide ((R.get (Fin.cast he.symm j)).2 = T+1-i)
  u j := decide ((C.get j).head? = some i)
  v j := decide ((C.get j).getLast? = some i)

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.contacts
