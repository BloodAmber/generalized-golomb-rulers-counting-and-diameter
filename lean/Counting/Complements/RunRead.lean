import Counting.Complements.RunGrid

namespace EarlyRank
open ComplementPairs.Stage Finset
variable {d n : ℕ}

private lemma TA (i : Fin d) : T d ≠ A i := by unfold T A; omega
private lemma TL (i : Fin d) : T d ≠ low i := by unfold T low cut; omega
private lemma AL (i j : Fin d) : A i ≠ low j := by unfold A low cut; omega
private lemma AA (i j : Fin d) : A i = A j ↔ i=j := by unfold A; omega
private lemma LL (i j : Fin d) : low i = low j ↔ i=j := by unfold low cut; omega

lemma countA (X : Grid d n) (l : List (Idx d n)) (i : Fin d) :
    hitA (word X l) i = (word X l).count (low i) ∧
    (word X l).count (low i) = (l.filter fun a => a.1.val.1 == i).length := by
  simp_rw [ha]
  induction l with
  | nil => simp [word,body,edges,TL]
  | cons a l ih =>
    rcases a with ⟨⟨⟨j,r⟩,hjr⟩,k⟩
    change j < r at hjr
    simp only [word,body,List.filter_cons] at *
    split_ifs <;>
      simp only [edges,List.count_cons,beq_iff_eq,TA,TL,AL,AA,LL,Ne.symm (AL _ _),
        false_and,and_false,if_false,add_zero,List.length_cons] at * <;>
      split_ifs <;> omega

def bit (X : Grid d n) (s : Cell d) (a : Idx d n) :=
  decide (a.1=s ∧ a.2.val < (X a.1).val)

lemma countB (X : Grid d n) (l : List (Idx d n)) (s : Cell d) :
    hitB (word X l) s = (l.filter (bit X s)).length := by
  rcases s with ⟨⟨i,j⟩,hij⟩
  change i < j at hij
  simp_rw [hb]
  induction l with
  | nil => simp [word,body,edges]
  | cons a l ih =>
    rcases a with ⟨⟨⟨u,v⟩,huv⟩,k⟩
    change u < v at huv
    simp only [word,body,bit,List.filter_cons,decide_eq_true_eq,Subtype.mk.injEq,Prod.mk.injEq] at *
    split_ifs <;>
      simp only [edges,TA,TL,AL,AA,LL,Ne.symm (AL _ _),false_and,and_false,if_false,add_zero,List.length_cons] at * <;>
      split_ifs <;> omega

private lemma ts (d : ℕ) : stage (T d) (T d) < cut d := by unfold stage T cut; omega
private lemma as' (i : Fin d) : stage (T d) (A i) < cut d := by unfold stage T A cut; omega
private lemma ls (i : Fin d) : ¬stage (T d) (low i) < cut d := by unfold stage T low cut; omega

lemma countLeft (X : Grid d n) (l : List (Idx d n)) (s : Cell d) :
    left (word X l) s = (l.filter (bit X s)).length := by
  rcases s with ⟨⟨i,j⟩,hij⟩
  change i < j at hij
  induction l with
  | nil => simp [word,body,left,early,ts,inside]
  | cons a l ih =>
    rcases a with ⟨⟨⟨u,v⟩,huv⟩,k⟩
    change u < v at huv
    simp only [word,body,bit,List.filter_cons,decide_eq_true_eq,Subtype.mk.injEq,Prod.mk.injEq] at *
    split_ifs <;>
      simp [left,early,List.filter_cons,ts,as',ls,inside,TA,AA] at * <;>
      (try split_ifs) <;> omega

end EarlyRank
#print axioms EarlyRank.countA
#print axioms EarlyRank.countB
#print axioms EarlyRank.countLeft
