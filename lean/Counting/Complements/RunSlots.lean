import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic

namespace RunSlots
open Finset
noncomputable section

abbrev Pattern (d n : ℕ) := Fin d → Fin d → Fin (n+1)
abbrev Slot (d n : ℕ) := (Fin d × Fin d × Fin n) ⊕ Fin (5*d*d*n+1)
abbrev Placement (d n : ℕ) := Fin d → Finset (Slot d n)
variable {d n : ℕ}

def full (i : Fin d) : Finset (Slot d n) :=
  univ.image (fun p : Fin d × Fin n => Sum.inl (i,p))

lemma size (i : Fin d) : (full (n:=n) i).card = d*n := by
  unfold full
  rw [card_image_of_injective _ (by intro a b h; simpa using h)]
  simp

def right (X : Pattern d n) (j : Fin d) : Slot d n → Bool
  | .inl (a,b,k) => decide (b = j ∧ k.val < (X a b).val)
  | .inr _ => false

lemma read (X : Pattern d n) (i j : Fin d) :
    ((full i).filter (fun s => right X j s)).card = (X i j).val := by
  let f : Fin (X i j).val → Slot d n := fun k => .inl (i,j,⟨k.val,by omega⟩)
  have h : (full i).filter (fun s => right X j s) = univ.image f := by
    ext s
    rcases s with ⟨a,b,k⟩ | t
    · simp [full,right,f]
      rintro rfl
      constructor
      · rintro ⟨rfl,hk⟩
        exact ⟨rfl,⟨k.val,hk⟩,rfl⟩
      · rintro ⟨rfl,l,hl⟩
        subst k
        exact ⟨rfl,l.isLt⟩
    · simp [full,f]
  rw [h,card_image_of_injective _ (by intro a b e; simp [f] at e; exact Fin.ext e)]
  simp

def legal (P : Placement d n) :=
  (∀ i, (P i).card = d*n) ∧ ∀ i j, i ≠ j → Disjoint (P i) (P j)

def accepts (X Y : Pattern d n) (P : Placement d n) :=
  legal P ∧ ∀ i, (P i ∩ full i).card = d*n ∧
    ∀ j, ((P i).filter (fun s => right X j s)).card = (Y i j).val

theorem forced (X Y : Pattern d n) (P : Placement d n) :
    accepts X Y P ↔ X = Y ∧ P = full := by
  constructor
  · rintro ⟨⟨hs,_⟩,ht⟩
    have hp : P = full := by
      funext i
      have he := (ht i).1
      exact (eq_of_subset_of_card_le inter_subset_left (by rw [hs,he])).symm.trans
        (eq_of_subset_of_card_le inter_subset_right (by rw [size,he]))
    subst P
    refine ⟨?_,rfl⟩
    funext i j
    exact Fin.ext ((read X i j).symm.trans ((ht i).2 j))
  · rintro ⟨rfl,rfl⟩
    refine ⟨⟨size,?_⟩,fun i => ⟨by rw [inter_self,size],read X i⟩⟩
    intro i j hij
    rw [disjoint_left]
    intro s hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,h⟩ := mem_image.mp hj
    simp at h
    exact hij h.1.symm

/-- A and B are the slots touching the requested left colour and any
right colour respectively. Separate saturated counters detect their intersection. -/
lemma saturate {S A B : Finset (Slot d n)} {i : Fin d}
    (hs : S.card = d*n) (hab : A ∩ B = full i) :
    (S ∩ A).card = d*n ∧ (S ∩ B).card = d*n ↔ (S ∩ full i).card = d*n := by
  have aux (C : Finset (Slot d n)) : (S ∩ C).card = d*n ↔ S ⊆ C := by
    constructor
    · intro h
      have e : S ∩ C = S := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact inter_eq_left.mp e
    · intro h
      rw [inter_eq_left.mpr h,hs]
  rw [← hab,aux,aux,aux,subset_inter_iff]

open scoped Classical in
theorem slot_rank (d n : ℕ) :
    (Matrix.of fun X Y : Pattern d n =>
      (((univ.filter (accepts X Y)).card : ℕ) : ℝ)).rank = (n+1)^(d^2) := by
  classical
  have he : (Matrix.of fun X Y : Pattern d n =>
      (((univ.filter (accepts X Y)).card : ℕ) : ℝ)) = 1 := by
    ext X Y
    have eq : accepts X Y = fun p => X = Y ∧ p = full := funext fun p => propext (forced X Y p)
    simp only [Matrix.of_apply,eq]
    by_cases h : X = Y <;> simp [Matrix.one_apply,eq,h,Finset.filter_eq']
  rw [he,Matrix.rank_one]
  simp [Pattern,Fintype.card_fun,pow_two,pow_mul]

end
end RunSlots
#print axioms RunSlots.forced
#print axioms RunSlots.slot_rank
#print axioms RunSlots.saturate
