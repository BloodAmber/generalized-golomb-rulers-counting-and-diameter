import Counting.Complements.MaskLift

namespace Orientation
open Finset
noncomputable section

variable {V α X Y : Type} [Fintype V] [DecidableEq V]

def margins (d : V → ℕ) (M : Table V) : Prop :=
  (∀ i, ∑ j, M i j = d i) ∧ (∀ j, ∑ i, M i j = d j)

def side (L : V → α × α) (p : α → Bool) := fun i => p (L i).2

omit [Fintype V] [DecidableEq V] in
lemma shift_assemble {L : V → α × α} {A B : Table V} (s : V → Bool)
    (ha : shift L A) (hb : shift L B) : shift L (assemble s A B) := by
  intro i j
  cases e : s i
  · simpa [assemble,e] using hb i j
  · simpa [assemble,e] using ha i j

omit [DecidableEq V] in
lemma splice_margins {L : V → α × α} {A B : Table V} {d : V → ℕ}
    (p : α → Bool) (ha : shift L A) (hb : shift L B)
    (ma : margins d A) (mb : margins d B) :
    margins d (assemble (side L p) A B) := by
  constructor
  · intro i
    cases e : side L p i <;> simp [assemble,e,ma.1,mb.1]
  · intro j
    have he (i : V) : assemble (side L p) A B i j =
        if p (L j).1 then A i j else B i j := by
      by_cases h : (L i).2 = (L j).1
      · simp [assemble,side,h,ite_apply]
      have az : A i j = 0 := Nat.eq_zero_of_not_pos (fun hp => h (ha i j hp))
      have bz : B i j = 0 := Nat.eq_zero_of_not_pos (fun hp => h (hb i j hp))
      simp [assemble,ite_apply,az,bz]
    simp_rw [he]
    cases e : p (L j).1 <;> simp [ma.2,mb.2]

theorem fixed_pair_rank [Fintype X] [Fintype Y]
    {L : V → α × α} (hl : Function.Injective L) (p : α → Bool)
    {r : V} (hr : p (L r).2 = false) {d : V → ℕ} (hd : ∀ i, 0 < d i) (hd1 : d r = 1)
    (A : X → Table V) (B : Y → Table V)
    (ha : ∀ x, shift L (A x) ∧ margins d (A x))
    (hb : ∀ y, shift L (B y) ∧ margins d (B y)) :
    (Matrix.of fun x y =>
      (Nat.card (pairWords L r (assemble (side L p) (A x) (B y))) : ℝ)).rank ≤
      (Fintype.card V - 1).choose (chosen (side L p)).card := by
  refine triple_rank hl (s:=side L p) (r:=r) hr A B ?_
    (fun x y => shift_assemble _ (ha x).1 (hb y).1)
  intro x y
  have hm := splice_margins p (ha x).1 (hb y).1 (ha x).2 (hb y).2
  exact ⟨fun i => (hm.1 i).trans (hm.2 i).symm,
    fun i => (hm.1 i).symm ▸ hd i,(hm.1 r).trans hd1⟩

end
end Orientation
#print axioms Orientation.splice_margins
#print axioms Orientation.fixed_pair_rank
