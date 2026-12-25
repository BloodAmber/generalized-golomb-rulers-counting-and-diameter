import Counting.Complements.RunInside

namespace EarlyRank
open ComplementPairs.Stage Adjacency Finset

abbrev Cell (d : ℕ) := {s : Fin d × Fin d // s.1 < s.2}
abbrev Grid (d n : ℕ) := Cell d → Fin (n+1)
abbrev Idx (d n : ℕ) := Cell d × Fin n
variable {d n : ℕ}

def T (d : ℕ) := 8*d+4
def cut (d : ℕ) := d+1
def A (i : Fin d) := 8*d+3-i.val
def low (i : Fin d) := cut d+i.val

def left (w : List ℕ) (s : Cell d) :=
  inside (A s.val.1) (A s.val.2) (early (T d) (cut d) w)
def hitA (w : List ℕ) (i : Fin d) := row (T d) w (low i) (d)
def hitB (w : List ℕ) (s : Cell d) :=
  row (T d) w (low s.val.1) (d+s.val.1.val-s.val.2.val)

lemma columns (s : Cell d) :
    cut d ≤ low s.val.1 ∧ low s.val.1 < T d / 2 ∧
    d+s.val.1.val-s.val.2.val ≤ d := by
  have := s.property
  unfold low cut T; omega

lemma ha (w : List ℕ) (i : Fin d) :
    hitA w i = edges (low i) (A i) w + edges (A i) (low i) w := by
  unfold hitA low cut T A
  apply RunContacts.pair_row <;> omega

lemma hb (w : List ℕ) (s : Cell d) :
    hitB w s = edges (low s.val.1) (A s.val.2) w + edges (A s.val.2) (low s.val.1) w := by
  unfold hitB low cut T A
  apply RunContacts.pair_row <;> omega

theorem constraint (w : List ℕ) (s : Cell d) :
    hitA w s.val.1 + hitB w s ≤ w.count (low s.val.1) + left w s := by
  rw [ha,hb]
  unfold left early
  have := s.property
  apply bridge
  all_goals
    simp only [stage,T,A,low,cut,decide_eq_true_eq,decide_eq_false_iff_not]
    omega

def body (X : Grid d n) : List (Idx d n) → List ℕ
  | [] => []
  | (s,k)::l =>
    let u := if k.val < (X s).val then A s.val.2 else T d
    let v := if k.val < (X s).val then T d else A s.val.2
    A s.val.1 :: low s.val.1 :: u :: v :: T d :: body X l

def word (X : Grid d n) (l : List (Idx d n)) := T d :: body X l

lemma valid (X : Grid d n) (l : List (Idx d n)) : AdjOk (T d) (word X l) := by
  induction l with
  | nil => simp [word,body,AdjOk]
  | cons a l ih =>
    rcases a with ⟨s,k⟩
    unfold word at *
    simp only [body,AdjOk,ih,and_true]
    unfold T low cut A
    split <;> repeat' first | apply And.intro | omega

lemma same (X Y : Grid d n) (l : List (Idx d n)) : (word X l).Perm (word Y l) := by
  apply List.perm_iff_count.mpr
  intro z
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨s,k⟩
    simp only [word,body,List.count_cons] at *
    by_cases hx : k.val < (X s).val <;> by_cases hy : k.val < (Y s).val <;>
      simp only [hx,hy,if_true,if_false] <;> omega

lemma size (X : Grid d n) (l : List (Idx d n)) : (word X l).length = 5*l.length+1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨s,k⟩
    simp only [word,body,List.length_cons] at *
    omega

lemma positive (X : Grid d n) (l : List (Idx d n)) :
    ∀ z ∈ word X l, 0 < z := by
  have h : ∀ z ∈ body X l, 0 < z := by
    induction l with
    | nil => simp [body]
    | cons a l ih =>
      rcases a with ⟨s,k⟩
      simp only [body,List.forall_mem_cons]
      unfold T low cut A
      split <;> simp <;> exact ⟨by omega,by omega,ih⟩
  simp [word,T]
  exact h

end EarlyRank
#print axioms EarlyRank.constraint
#print axioms EarlyRank.same
#print axioms EarlyRank.valid
