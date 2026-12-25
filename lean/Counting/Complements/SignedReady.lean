import Counting.Complements.SignedTwo

namespace SignedCover
open Matrix Finset
variable {R : Type} [CommRing R] {n : ℕ}

def Ready (p : ℕ) (A : Square R n) : Prop :=
  ∀ i j, (i.val < p ∧ j.val < p) ∨ i.val = j.val → A i j = 0

lemma jump (p : Fin (n+1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val+1 := by
  unfold Fin.succAbove
  split <;> rename_i h
  · exact (if_pos (show i.val < p.val from h)).symm
  · exact (if_neg (show ¬i.val < p.val from h)).symm

lemma Ready.drop {A : Square R (n+1)} {p : ℕ} (h : Ready (p+1) A)
    {i j : Fin (n+1)} (hi : i.val ≤ p) (hj : j.val ≤ p) :
    Ready p (minor A i j) := by
  intro a b hab
  apply h
  rw [jump,jump]
  split_ifs <;> omega

abbrev older (r : Fin (n+1)) := (Iic r).image Fin.castSucc

lemma mem_older {r : Fin (n+1)} {i : Fin (n+2)} :
    i ∈ older r ↔ i.val ≤ r.val := by
  rw [older,mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact (show j ≤ r from mem_Iic.mp hj)
  · intro h
    exact ⟨⟨i.val,by omega⟩,mem_Iic.mpr h,Fin.ext rfl⟩

variable {A : Square R (n+2)} {r : Fin (n+1)}

lemma Ready.wait (h : Ready (r.val+1) A) :
    Ready (r.val+2) (waitCol (defer A r.succ (older r)) r.succ (older r)) := by
  intro a b hab
  simp only [waitCol,defer,transpose_apply,of_apply,mem_older,Fin.ext_iff,Fin.val_succ]
  split_ifs <;> first | rfl | apply h; omega

lemma Ready.left (h : Ready (r.val+1) A) {i : Fin (n+2)} (hi : i ∈ older r) :
    Ready (r.val+1) (minor (defer A r.succ (older r)) i r.succ) := by
  have he := h.wait.drop (i:=i) (j:=r.succ)
    (by have := mem_older.mp hi; omega) (by simp)
  simpa only [minor,waitCol,defer,Matrix.ext_iff,transpose_apply,submatrix_apply,
    of_apply,Fin.succAbove_ne,ne_eq,not_true_eq_false,false_and,if_false,Ready] using he

lemma Ready.right (h : Ready (r.val+1) A) {j : Fin (n+1)} (hj : j ∈ Iic r) :
    Ready (r.val+1) (waitCol (minor A r.succ j.castSucc) r (Iic r)) := by
  have hj' : j.val ≤ r.val := (show j ≤ r from mem_Iic.mp hj)
  intro a b hab
  simp only [waitCol,defer,transpose_apply,of_apply,mem_Iic,minor,submatrix_apply,
    Fin.ext_iff,Fin.le_def]
  split
  · rfl
  · apply h
    rw [jump,jump,Fin.val_succ]
    change _ ∨ _ = (if b.val < j.val then b.val else b.val+1)
    have hjc : j.castSucc.val = j.val := rfl
    split_ifs <;> omega

lemma Ready.both (h : Ready (r.val+1) A) {i j : Fin (n+1)}
    (hi : i ∈ Iic r) (hj : j ∈ Iic r) :
    Ready r.val (minor (minor A r.succ j.castSucc) i r) := by
  have he := (h.right hj).drop (i:=i) (j:=r) (show i ≤ r from mem_Iic.mp hi) le_rfl
  simpa only [minor,waitCol,defer,transpose_apply,submatrix_apply,
    of_apply,Fin.succAbove_ne,ne_eq,not_true_eq_false,false_and,if_false,Ready] using he

end SignedCover
#print axioms SignedCover.Ready.both
