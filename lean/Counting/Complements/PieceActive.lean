import Counting.Complements.RunJoin

namespace Orientation

variable {V : Type} [Fintype V] [DecidableEq V]

def trim (p : V → Prop) (M : Table V) : Table {i // p i} :=
  fun i j => M i.val j.val

omit [Fintype V] [DecidableEq V] in
private lemma chain_map {p : V → Prop} (r a : {i // p i}) (w : List {i // p i}) :
    chain r.val a.val (w.map Subtype.val) =
      (chain r a w).map (Prod.map Subtype.val Subtype.val) := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih => simp only [chain, List.map_cons, Prod.map_apply, ih]

omit [Fintype V] in
private lemma count_map_val {p : V → Prop} (l : List ({i // p i} × {i // p i}))
    (i j : {i // p i}) :
    (l.map (Prod.map Subtype.val Subtype.val)).count (i.val, j.val) = l.count (i, j) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨a, b⟩
    simp [List.count_cons, Prod.ext_iff, Subtype.ext_iff, ih]

omit [Fintype V] in
theorem trim_count (p : V → Prop) (M : Table V) (r : V) (hr : p r)
    (hz : ∀ i j, M i j ≠ 0 → p i ∧ p j) :
    Nat.card (inventory r M) =
      Nat.card (inventory (⟨r, hr⟩ : {i // p i}) (trim p M)) := by
  let r' : {i // p i} := ⟨r, hr⟩
  have hbij : Set.BijOn (List.map Subtype.val) (inventory r' (trim p M)) (inventory r M) := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw i j
      rw [show chain r r (w.map Subtype.val) =
          (chain r' r' w).map (Prod.map Subtype.val Subtype.val) from chain_map r' r' w]
      by_cases h : p i ∧ p j
      · simpa [trim] using (count_map_val (chain r' r' w) ⟨i, h.1⟩ ⟨j, h.2⟩).trans
          (hw ⟨i, h.1⟩ ⟨j, h.2⟩)
      · have hm0 : M i j = 0 := Classical.byContradiction fun hne => h (hz i j hne)
        rw [hm0, List.count_eq_zero]
        intro hmem
        rcases List.mem_map.mp hmem with ⟨⟨a, b⟩, _, hab⟩
        have hi : a.val = i := congrArg Prod.fst hab
        have hj : b.val = j := congrArg Prod.snd hab
        exact h ⟨hi ▸ a.property, hj ▸ b.property⟩
    · intro u _ v _ huv
      exact List.map_injective_iff.mpr Subtype.val_injective huv
    · intro w hw
      have hpw : ∀ x ∈ w, p x := by
        intro x hx
        have hmem : x ∈ (chain r r w).map Prod.fst := by
          rw [chain_source]
          exact List.mem_cons_of_mem r hx
        rcases List.mem_map.mp hmem with ⟨⟨a, b⟩, hab, rfl⟩
        have hpos : 0 < (chain r r w).count (a, b) := List.count_pos_iff.mpr hab
        rw [hw a b] at hpos
        exact (hz a b hpos.ne').1
      let w' : List {i // p i} := w.attach.map fun x => ⟨x.1, hpw x.1 x.2⟩
      have hmap : w'.map Subtype.val = w := by
        simp [w']
      refine ⟨w', ?_, hmap⟩
      intro i j
      rw [← count_map_val (chain r' r' w') i j, ← chain_map r' r' w', hmap]
      exact hw i.val j.val
  exact (Nat.card_congr (hbij.equiv _)).symm

end Orientation
#print axioms Orientation.trim_count
