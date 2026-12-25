import Counting.Complements.RunTrace

namespace Pieces
open Orientation Finset
noncomputable section
variable {α γ : Type} [DecidableEq γ] [Fintype γ]
variable (p : α → Bool) (first last : List α → γ)

omit [DecidableEq γ] [Fintype γ] in
def encode (w : List α) := (encode_unique p first last w).choose

omit [DecidableEq γ] [Fintype γ] in
lemma spec (w : List α) : records p first last w (encode p first last w) :=
  (encode_unique p first last w).choose_spec.1

abbrev Lists (α γ : Type) := Key γ → List (List α)

def data (w : List α) : Lists α γ := buckets (encode p first last w).2

def table (D : Lists α γ) : Table (Port γ) := fun x y => (D (x,y)).length

def compatible (D : Lists α γ) : Prop :=
  ∀ e, ∀ u ∈ D e, allowed p first last (e,u)

omit [Fintype γ] in
lemma local_lists (m : List (Mark α γ)) :
    compatible p first last (buckets m) ↔ ∀ a ∈ m, allowed p first last a := by
  constructor
  · rintro h ⟨e,u⟩ ha
    exact h e u (List.mem_map.mpr ⟨(e,u),List.mem_filter.mpr ⟨ha,by simp⟩,rfl⟩)
  · intro h e u hu
    obtain ⟨⟨f,v⟩,hm,hv⟩ := List.mem_map.mp hu
    obtain ⟨ht,he⟩ := List.mem_filter.mp hm
    simp at he
    subst f
    exact hv ▸ h (e,v) ht

lemma outgoing (l : List (Key γ)) (x : Port γ) :
    ∑ y, l.count (x,y) = (l.map Prod.fst).count x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨b,c⟩
    by_cases h : b=x
    · subst b
      simp [List.count_cons,sum_add_distrib,ih]
    simpa [List.count_cons,h] using ih

lemma inventory_iff {V : Type} [DecidableEq V] [BEq V] [LawfulBEq V] (r : V)
    (M : Table V) (z : List V) :
    z ∈ inventory r M ↔ ∀ i j, (chain r r z).count (i,j) = M i j := by
  have hb {β : Type} [DecidableEq β] [BEq β] [LawfulBEq β] (a b : β) :
      (a == b) = decide (a = b) := by apply Bool.eq_iff_iff.mpr; simp
  simp only [inventory,Set.mem_setOf_eq,List.count_eq_countP,hb]

lemma fibre_bij (D : Lists α γ) (hc : compatible p first last D)
    (hr : ∑ y, table D none y = 1) :
    Set.BijOn (fun w => (encode p first last w).1)
      {w | data p first last w = D} (inventory none (table D)) := by
  refine ⟨?_,?_,?_⟩
  · intro w hw
    apply (inventory_iff _ _ _).mpr
    intro i j
    change buckets (encode p first last w).2 = D at hw
    rw [table,← hw,bucket_length,(spec p first last w).1]
  · intro w hw v hv he
    let a := encode p first last w
    let b := encode p first last v
    have h : ∀ e, (D e).length = (chain none none a.1).count e := by
      intro e
      change buckets a.2 = D at hw
      rw [← hw,bucket_length]
      exact congrArg (List.count e) (spec p first last w).1
    have ha : a.2.map Prod.fst = chain none none a.1 ∧ buckets a.2 = D :=
      ⟨(spec p first last w).1,hw⟩
    have hb : b.2.map Prod.fst = chain none none a.1 ∧ buckets b.2 = D := by
      change a.1 = b.1 at he
      rw [he]
      exact ⟨(spec p first last v).1,hv⟩
    have hm := (bucket_replay _ _ h).unique ha hb
    exact (spec p first last w).2.2.2.symm.trans
      ((congrArg (fun m : List (Mark α γ) => (m.map Prod.snd).flatten) hm).trans
      (spec p first last v).2.2.2)
  · intro z hz
    replace hz := (inventory_iff _ _ _).mp hz
    have hn : none ∉ z := by
      have h : ∑ y, (chain none none z).count (none,y) = 1 := by
        simp_rw [show ∀ y, (chain none none z).count (none,y) = table D none y from hz none]
        exact hr
      rw [outgoing,chain_source,List.count_cons_self] at h
      exact List.count_eq_zero.mp (by omega)
    obtain ⟨m,⟨hm,hb⟩,_⟩ := bucket_replay (chain none none z) D
      (by rintro ⟨i,j⟩; exact (hz i j).symm)
    let w := (m.map Prod.snd).flatten
    have hs : records p first last w (z,m) :=
      ⟨hm,hn,(local_lists p first last m).mp (by rw [hb]; exact hc),rfl⟩
    have he := (encode_unique p first last w).unique (spec p first last w) hs
    exact ⟨w,by change data p first last w = D; rw [data,he]; exact hb,by exact congrArg Prod.fst he⟩

theorem fibre_count (D : Lists α γ) (hc : compatible p first last D)
    (hr : ∑ y, table D none y = 1) :
    Nat.card {w | data p first last w = D} = Nat.card (inventory none (table D)) :=
  Nat.card_congr ((fibre_bij p first last D hc hr).equiv _)

end
end Pieces
#print axioms Pieces.fibre_bij
#print axioms Pieces.fibre_count
