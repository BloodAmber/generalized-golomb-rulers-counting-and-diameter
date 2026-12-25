import Counting.Complements.SignedShape

namespace SignedCover
open Adjacency Finset

def blocks : List Token → List Gaps
  | [] => []
  | .inl u :: t => u :: blocks t
  | .inr _ :: t => blocks t

def singles : List Token → Gaps
  | [] => []
  | .inl _ :: t => singles t
  | .inr x :: t => x :: singles t

lemma separate (t : List Token) : t.Perm (mixed (blocks t) (singles t)) := by
  induction t with
  | nil => exact .refl _
  | cons x t ih =>
    cases x with
    | inl u => exact ih.cons _
    | inr a =>
      apply (ih.cons _).trans
      exact List.perm_middle.symm

noncomputable def inventory (q : Shape) :=
  mixed (blocks q.2.1.toList) (singles q.2.1.toList)

lemma inventory_eq (q : Shape) : (↑(inventory q) : Multiset Token) = q.2.1 := by
  exact (Multiset.coe_eq_coe.mpr (separate q.2.1.toList).symm).trans (Multiset.coe_toList _)

def classes (p : ℕ → Bool) (ws : Gaps) : Finset Shape :=
  ws.permutations.toFinset.image (shape p)

theorem class_spec {p : ℕ → Bool} {ws : Gaps} (hl : ∃ x ∈ ws, p x = false)
    {q : Shape} (hq : q ∈ classes p ws) :
    early p q.1 ∧ early p q.2.2 ∧ singles q.2.1.toList ≠ [] ∧
    (unpack (q.1,inventory q,q.2.2)).Perm ws := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
  have hp := List.mem_permutations.mp (List.mem_toFinset.mp hw)
  have hi := inventory_eq (shape p w)
  have h := parse_spec p w
  unfold shape at *
  generalize parse p w = c at *
  obtain ⟨u,t,v⟩ := c
  obtain ⟨hu,hv,ht,he⟩ := h
  have ht' : Path p t := by
    rcases ht with ⟨rfl,rfl⟩|ht
    · simp [unpack] at he
      subst w
      obtain ⟨x,hx,hf⟩ := hl
      exact absurd (hu x (hp.mem_iff.mpr hx)) (by simp [hf])
    · exact ht
  have hm : (inventory (u,↑t,v)).Perm t := Multiset.coe_eq_coe.mp hi
  refine ⟨hu,hv,?_,(unpack_perm hm).trans (by rw [he]; exact hp)⟩
  intro e
  obtain ⟨x,hx⟩ : ∃ x, Sum.inr x ∈ t := by cases ht' <;> exact ⟨_,List.mem_cons_self⟩
  have ha := hm.mem_iff.mpr hx
  unfold inventory mixed at ha
  rw [e] at ha
  simp at ha

end SignedCover
#print axioms SignedCover.class_spec
