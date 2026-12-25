import Counting.Complements.MaskRows

namespace Orientation
open LastExit Finset
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

structure Admissible (r : V) (M : Table V) : Prop where
  balance : ∀ i, ∑ j, M i j = ∑ j, M j i
  positive : ∀ i, 0 < ∑ j, M i j
  root : ∑ j, M r j = 1

abbrev Arc (M : Table V) := Σ i : V, Σ j : V, Fin (M i j)

variable (M : Table V)

lemma out_card (i : V) : Fintype.card {a : Arc M // a.1 = i} = ∑ j, M i j := by
  let e : {a : Arc M // a.1 = i} ≃ (Σ j : V, Fin (M i j)) :=
    { toFun := fun a => a.property ▸ a.val.2
      invFun := fun b => ⟨⟨i,b⟩,rfl⟩
      left_inv := by rintro ⟨⟨i,b⟩,rfl⟩; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp

lemma in_card (j : V) : Fintype.card {a : Arc M // a.2.1 = j} = ∑ i, M i j := by
  let e : {a : Arc M // a.2.1 = j} ≃ (Σ i : V, Fin (M i j)) :=
    { toFun := fun a => ⟨a.val.1, Fin.cast (congrArg (M a.val.1) a.property) a.val.2.2⟩
      invFun := fun b => ⟨⟨b.1,j,b.2⟩,rfl⟩
      left_inv := by rintro ⟨⟨i,k,b⟩,rfl⟩; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e]
  simp

variable {r : V} (h : Admissible r M)

def graph (h : Admissible r M) : BalancedDigraph V (Arc M) where
  src a := a.1
  dst a := a.2.1
  balanced i := (out_card M i).trans ((h.balance i).trans (in_card M i).symm)
  nonempty_out i := by
    have hc := h.positive i
    rw [← out_card,Fintype.card_pos_iff] at hc
    obtain ⟨a,ha⟩ := hc.some
    exact ⟨a,ha⟩

lemma counts_graph : counts (graph M h) = M := by
  funext i j
  let e : {a : Arc M // arcType (graph M h) a = (i,j)} ≃ Fin (M i j) :=
    { toFun := by
        rintro ⟨⟨k,l,b⟩,he⟩
        change (k,l) = (i,j) at he
        cases he
        exact b
      invFun := fun b => ⟨⟨i,j,b⟩,rfl⟩
      left_inv := by
        rintro ⟨⟨k,l,b⟩,he⟩
        change (k,l) = (i,j) at he
        cases he
        rfl
      right_inv := fun _ => rfl }
  rw [counts,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin]

lemma unique_root (h : Admissible r M) : ∃ a : Arc M, ∀ b : Arc M, b.1 = r ↔ b = a := by
  have hc := h.root
  rw [← out_card,Fintype.card_eq_one_iff] at hc
  obtain ⟨a,ha⟩ := hc
  exact ⟨a.val, fun b => ⟨fun hb => congrArg Subtype.val (ha ⟨b,hb⟩), by rintro rfl; exact a.property⟩⟩

def words (h : Admissible r M) := traces (graph M h) (unique_root M h).choose

lemma words_det : (Nat.card (words M h) : ℝ) = (normalized r M).det := by
  have hr := (unique_root M h).choose_spec
  have he : (graph M h).src (unique_root M h).choose = r := (hr _).mpr rfl
  rw [words,trace_det _ _ (fun a ha => (hr a).mp (ha.trans he)),he,counts_graph]

end
end Orientation
#print axioms Orientation.words_det
