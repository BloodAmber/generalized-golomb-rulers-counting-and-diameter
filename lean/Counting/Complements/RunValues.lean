import Counting.Complements.RunRead

namespace EarlyRank
open Finset
noncomputable section
variable {d n : ℕ}

def indices (d n : ℕ) : List (Idx d n) := univ.toList
def witness (X : Grid d n) := word X (indices d n)

lemma card_length (f : Idx d n → Bool) :
    ((indices d n).filter f).length = (univ.filter fun a => f a).card := by
  unfold indices
  rw [← List.toFinset_card_of_nodup ((nodup_toList univ).filter f)]
  simp [List.toFinset_filter]

lemma cells (d : ℕ) : Fintype.card (Cell d) = d.choose 2 := by
  let f : (Cell d ⊕ Cell d) ≃ {s : Fin d × Fin d // s.1 ≠ s.2} :=
    { toFun := Sum.elim (fun s => ⟨s.val,s.property.ne⟩)
        (fun s => ⟨(s.val.2,s.val.1),s.property.ne'⟩)
      invFun := fun s => if h : s.val.1 < s.val.2 then .inl ⟨s.val,h⟩
        else .inr ⟨(s.val.2,s.val.1),lt_of_le_of_ne (le_of_not_gt h) s.property.symm⟩
      left_inv := by
        rintro (⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩)
        · change i < j at h; simp [h]
        · change i < j at h; simp [not_lt.mpr h.le]
      right_inv := by
        rintro ⟨⟨i,j⟩,h⟩
        dsimp
        split <;> rfl }
  let e : Fin d ≃ {s : Fin d × Fin d // s.1 = s.2} :=
    ⟨fun i => ⟨(i,i),rfl⟩,fun s => s.val.1,fun _ => rfl,by
      rintro ⟨⟨i,j⟩,h⟩
      change i = j at h; subst j; rfl⟩
  have h := Fintype.card_congr f
  change Fintype.card (Cell d ⊕ Cell d) =
    Fintype.card {s : Fin d × Fin d // ¬s.1 = s.2} at h
  rw [Fintype.card_sum,Fintype.card_subtype_compl,← Fintype.card_congr e,
    Fintype.card_prod,Fintype.card_fin] at h
  rw [Nat.choose_two_right,Nat.mul_sub,Nat.mul_one]
  omega

lemma values (X : Grid d n) (s : Cell d) :
    left (witness X) s = (X s).val ∧ hitB (witness X) s = (X s).val := by
  unfold witness
  rw [countLeft,countB,card_length]
  let g : Fin (X s).val → Idx d n := fun k => (s,⟨k.val,by omega⟩)
  have he : (univ.filter fun a : Idx d n => bit X s a) = univ.image g := by
    ext ⟨t,k⟩
    simp only [mem_filter,mem_univ,true_and,bit,decide_eq_true_eq,mem_image,g,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,hk⟩
      exact ⟨⟨k.val,hk⟩,rfl,rfl⟩
    · rintro ⟨l,rfl,rfl⟩
      exact ⟨rfl,l.isLt⟩
  rw [he,card_image_of_injective _ (by intro a b e; simp [g] at e; exact Fin.ext e)]
  simp

end
end EarlyRank
#print axioms EarlyRank.cells
#print axioms EarlyRank.values
