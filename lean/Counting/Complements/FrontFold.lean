import Counting.Complements.FrontVisible
import Counting.Complements.RunValues

namespace ComplementPairs.Stage
open Finset
noncomputable section
variable {h m : ℕ}

abbrev Fold (h m : ℕ) :=
  (Fin (h+1) → Fin (m+2)) × (EarlyRank.Cell (h+1) → Fin (2*m+3))

def foldCode (C : Code h m) : Fold h m :=
  (fun i => C i i, fun s =>
    ⟨(C s.val.1 s.val.2).val + (C s.val.2 s.val.1).val,by omega⟩)

lemma fold_card (h m : ℕ) :
    Fintype.card (Fold h m) = (m+2)^(h+1) * (2*m+3)^((h+1).choose 2) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,EarlyRank.cells]
  simp

lemma folded_add {C D : Code h m} (he : foldCode C = foldCode D) (i j : Fin (h+1)) :
    (C i j).val + (C j i).val = (D i j).val + (D j i).val := by
  have aux (a b : Fin (h+1)) (hab : a < b) :
      (C a b).val + (C b a).val = (D a b).val + (D b a).val :=
    congrArg Fin.val (congrFun (congrArg Prod.snd he) ⟨(a,b),hab⟩)
  rcases lt_trichotomy i j with h|rfl|h
  · exact aux _ _ h
  · have h : C i i = D i i := congrFun (congrArg Prod.fst he) i
    rw [h]
  · rw [add_comm,aux _ _ h,add_comm]

lemma unpack_double (T c : ℕ) (C : Code h m) (g : Cost) (hg : ∀ a b, g a b = g b a) :
    unpack T c C g + unpack T c C g =
    ∑ i, ∑ j, (((C i j).val + (C j i).val : ℕ) : ℝ) * g (label T c i) (label T c j) := by
  simp only [unpack,Nat.cast_add,add_mul,sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hg]

lemma restore_view (T c : ℕ) {C D : Code h m} (he : foldCode C = foldCode D) :
    sameView (restore T c C) (restore T c D) := by
  intro g k hg hk
  let u : Cost := fun a b => g a b + if a ≠ 0 ∧ b ≠ 0 then k a b else 0
  have hu (a b : ℕ) : u a b = u b a := by
    unfold u
    rw [hg a b,hk a b]
    simp [and_comm]
  have h1 := unpack_double T c C u hu
  simp_rw [folded_add he] at h1
  change unpack T c C u = unpack T c D u
  linarith only [h1,unpack_double T c D u hu]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.fold_card
#print axioms ComplementPairs.Stage.restore_view
