import Counting.Complements.RunContacts
import Counting.Complements.BandRows

namespace RunContacts
open ComplementPairs.Stage Adjacency Finset

lemma pair_row {T a b k : ℕ} (ha : 0 < a) (hab : a < b) (hq : a < T/2)
    (hk : k < a) (hs : a+b=T+k) (w : List ℕ) :
    row T w a k = edges a b w + edges b a w := by
  have hm : a ∈ Ico 1 (T+k) := mem_Ico.mpr (by omega)
  have hn : b ∈ (Ico 1 (T+k)).erase a := mem_erase.mpr ⟨by omega,mem_Ico.mpr (by omega)⟩
  unfold row
  rw [if_neg (by omega),zero_add,← add_sum_erase _ _ hm,sum_eq_single_of_mem b hn]
  · simp [rowIndex, show T+k-a=b by omega, show T+k-b=a by omega,
      min_eq_left hab.le,min_eq_right hab.le,min_eq_right hq.le]
  intro j hj hjb
  have hja := ne_of_mem_erase hj
  exact if_neg (by unfold rowIndex; omega)

lemma outgoing (a b z : ℕ) (h : a ≠ b) (w : List ℕ) :
    edges z a w + edges z b w ≤ w.count z := by
  match w with
  | [] => simp [edges]
  | [x] => simp [edges]
  | x::y::w =>
    have ih := outgoing a b z h (y::w)
    rw [edges,edges,List.count_cons]
    simp only [beq_iff_eq]
    split_ifs <;> omega

lemma incoming (a b z : ℕ) (h : a ≠ b) (w : List ℕ) :
    edges a z w + edges b z w ≤ w.tail.count z := by
  match w with
  | [] => simp [edges]
  | [x] => simp [edges]
  | x::y::w =>
    have ih := incoming a b z h (y::w)
    rw [edges,edges,List.tail_cons,List.count_cons]
    simp only [List.tail_cons,beq_iff_eq] at *
    split_ifs <;> omega

def T (h : ℕ) := 2*h+6
def p (h : ℕ) := h+1
def c (h : ℕ) := h+2
def high {h : ℕ} (i : Fin h) := h+5+i.val

def L (h : ℕ) (w : List ℕ) (i : Fin h) := row (T h) w (p h) i.val
def R (h : ℕ) (w : List ℕ) (i : Fin h) := row (T h) w (c h) (i.val+1)

lemma contacts {h : ℕ} (w : List ℕ) (i : Fin h) :
    L h w i = edges (p h) (high i) w + edges (high i) (p h) w ∧
    R h w i = edges (c h) (high i) w + edges (high i) (c h) w := by
  unfold L R high p c T
  constructor <;> apply pair_row <;> omega

lemma capacity {h : ℕ} (w : List ℕ) (i : Fin h) :
    L h w i + R h w i ≤ 2*w.count (high i) := by
  rw [(contacts w i).1,(contacts w i).2]
  have hne : p h ≠ c h := by unfold p c; omega
  have hi := incoming _ _ (high i) hne w
  have ho := outgoing _ _ (high i) hne w
  have ht : w.tail.count (high i) ≤ w.count (high i) := by
    cases w <;> simp [List.count_cons]
  omega

end RunContacts
#print axioms RunContacts.capacity
