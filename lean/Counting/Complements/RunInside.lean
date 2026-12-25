import Counting.Complements.RunCapacity

namespace EarlyRank
open ComplementPairs.Stage

def inside (a b : ℕ) : List ℕ → ℕ
  | [] | [_] => 0
  | x::y::t => (if (x=a ∨ x=b) ∧ (y=a ∨ y=b) then 1 else 0) + inside a b (y::t)

def touch (l a b : ℕ) (w : List ℕ) :=
  edges l a w + edges a l w + (edges l b w + edges b l w)

def spare (l a b : ℕ) : List ℕ → ℕ
  | [] => 0
  | [x] => if x=l then 1 else 0
  | x::y::_ => if x=l ∧ y≠a ∧ y≠b then 1 else 0

variable {a b l : ℕ} {f : ℕ → Bool}

lemma mono (a b x : ℕ) (f : ℕ → Bool) (w : List ℕ) :
    inside a b (w.filter f) ≤ inside a b ((x::w).filter f) := by
  rw [List.filter_cons]
  split
  · cases w.filter f <;> simp [inside]
  exact le_rfl

lemma pay (ha : f a = true) (hb : f b = true) (hl : f l = false)
    (x : ℕ) (t : List ℕ) (hx : x=a ∨ x=b) :
    1 + inside a b ((l::t).filter f) ≤
      spare l a b (l::t) + inside a b ((x::l::t).filter f) := by
  have fx : f x = true := hx.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
  cases t with
  | nil => simp [spare,inside,hl,fx]
  | cons y t =>
    by_cases hy : y=a ∨ y=b
    · have fy : f y = true := hy.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
      simp [List.filter_cons,hl,fx,fy,inside,hx,hy]
    have h := mono a b x f (l::y::t)
    rw [spare,if_pos (by tauto)]
    omega

lemma account (ha : f a = true) (hb : f b = true) (hl : f l = false)
    (hab : a ≠ b) (w : List ℕ) :
    touch l a b w + spare l a b w ≤ w.count l + inside a b (w.filter f) := by
  match w with
  | [] => simp [touch,edges,spare]
  | [x] => simp [touch,edges,spare,List.count_cons,beq_iff_eq]
  | x::y::t =>
    have ih := account ha hb hl hab (y::t)
    have h := mono a b x f (y::t)
    have hla : l ≠ a := by rintro rfl; simp_all
    have hlb : l ≠ b := by rintro rfl; simp_all
    have ht : touch l a b (x::y::t) =
        (if x=l ∧ (y=a ∨ y=b) then 1 else 0) +
        (if y=l ∧ (x=a ∨ x=b) then 1 else 0) + touch l a b (y::t) := by
      unfold touch
      simp only [edges]
      split_ifs <;> omega
    rw [ht,spare,List.count_cons]
    simp only [beq_iff_eq]
    by_cases hy : y=l ∧ (x=a ∨ x=b)
    · obtain ⟨hy,hx⟩ := hy
      subst y
      have hp := pay ha hb hl x t hx
      split_ifs <;> omega
    rw [if_neg hy]
    split_ifs <;> omega

theorem bridge (ha : f a = true) (hb : f b = true) (hl : f l = false)
    (hab : a ≠ b) (w : List ℕ) :
    touch l a b w ≤ w.count l + inside a b (w.filter f) :=
  (Nat.le_add_right _ _).trans (account ha hb hl hab w)

end EarlyRank
#print axioms EarlyRank.bridge
