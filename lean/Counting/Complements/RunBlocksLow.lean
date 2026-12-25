import Counting.Complements.RunCapacity

namespace RunContacts
open ComplementPairs.Stage Adjacency Finset
variable {h n : ℕ}

abbrev Idx (h n : ℕ) := Fin h × Fin n

def body (x : Box h n) : List (Idx h n) → List ℕ
  | [] => []
  | a::l =>
    let u := if a.2.val < (x a.1).val then p h else c h
    let v := if a.2.val < (x a.1).val then c h else p h
    u :: high a.1 :: u :: T h :: v :: T h :: v :: T h :: body x l

def word (x : Box h n) (l : List (Idx h n)) := T h :: body x l

lemma valid (x : Box h n) (l : List (Idx h n)) : AdjOk (T h) (word x l) := by
  induction l with
  | nil => simp [word,body,AdjOk]
  | cons a l ih =>
    unfold word at *
    simp only [body,AdjOk,ih,and_true]
    unfold T p c high
    split <;> repeat' first | apply And.intro | omega

lemma same (x y : Box h n) (l : List (Idx h n)) : (word x l).Perm (word y l) := by
  apply List.perm_iff_count.mpr
  intro z
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [word,body,List.count_cons] at *
    by_cases hx : a.2.val < (x a.1).val <;> by_cases hy : a.2.val < (y a.1).val <;>
      simp only [hx,hy,if_true,if_false] <;> omega

lemma size (x : Box h n) (l : List (Idx h n)) : (word x l).length = 8*l.length+1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [word,body,List.length_cons] at *
    omega

lemma high_count (x : Box h n) (i : Fin h) (l : List (Idx h n)) :
    (word x l).count (high i) = (l.filter fun a => a.1 == i).length := by
  have ht : T h ≠ high i := by unfold T high; omega
  have hp : p h ≠ high i := by unfold p high; omega
  have hc : c h ≠ high i := by unfold c high; omega
  have hi (j : Fin h) : high j = high i ↔ j = i := by unfold high; omega
  induction l with
  | nil => simp [word,body,ht]
  | cons a l ih =>
    simp only [word,body,List.count_cons,beq_iff_eq,List.filter_cons,ht,hp,hc,hi,
      if_false,add_zero] at *
    split_ifs <;> simp_all only [ht,hp,hc,if_false,add_zero,List.length_cons]

end RunContacts
#print axioms RunContacts.same
#print axioms RunContacts.high_count
