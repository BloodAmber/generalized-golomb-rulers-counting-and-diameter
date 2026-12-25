import Counting.Complements.MaskLaw

namespace Orientation
open Finset
noncomputable section
variable {V α X Y : Type} [Fintype V] [DecidableEq V]

/-- The cyclic list of consecutive pairs starts with the distinguished pair r.
The transition table of these pairs records overlapping triples. -/
def pairWords (L : V → α × α) (r : V) (M : Table V) : Set (List α) :=
  {w | ∃ z ∈ inventory r M, chain (L r).1 (L r).1 w = (r::z).map L}

def shift (L : V → α × α) (M : Table V) :=
  ∀ i j, 0 < M i j → (L i).2 = (L j).1

omit [Fintype V] [DecidableEq V] in
lemma lift_chain (L : V → α × α) (r a : V) (z : List V)
    (h : ∀ p ∈ chain r a z, (L p.1).2 = (L p.2).1) :
    chain (L r).1 (L a).1 (z.map fun i => (L i).1) = (a::z).map L := by
  induction z generalizing a with
  | nil =>
    have he : (L a).2 = (L r).1 := h (a,r) (by simp [chain])
    simp [chain,← he]
  | cons b z ih =>
    have he : (L a).2 = (L b).1 := h (a,b) (by simp [chain])
    have ht := ih b (fun p hp => h p (by simp [chain,hp]))
    rw [List.map_cons,chain,ht]
    simp [← he]

omit [Fintype V] in
theorem pair_card {L : V → α × α} (hl : Function.Injective L) (r : V)
    {M : Table V} (hs : shift L M) :
    Nat.card (pairWords L r M) = Nat.card (inventory r M) := by
  have he (z : List V) (hz : z ∈ inventory r M) :
      chain (L r).1 (L r).1 (z.map fun i => (L i).1) = (r::z).map L := by
    apply lift_chain
    rintro ⟨i,j⟩ hp
    apply hs
    rw [← hz i j]
    exact List.count_pos_iff.mpr hp
  have hb : Set.BijOn (List.map fun i => (L i).1) (inventory r M) (pairWords L r M) := by
    refine ⟨fun z hz => ⟨z,hz,he z hz⟩,?_,?_⟩
    · intro z hz t ht hzt
      have h := he z hz
      rw [hzt,he t ht] at h
      exact (List.cons.inj ((List.map_injective_iff.mpr hl) h.symm)).2
    · rintro w ⟨z,hz,hw⟩
      refine ⟨z,hz,?_⟩
      have h := (he z hz).trans hw.symm
      simpa only [chain_source,List.cons.injEq,true_and] using congrArg (List.map Prod.fst) h
  exact (Nat.card_congr (hb.equiv _)).symm

theorem triple_rank [Fintype X] [Fintype Y] {L : V → α × α}
    (hl : Function.Injective L) {s : V → Bool} {r : V} (hr : s r = false)
    (A : X → Table V) (B : Y → Table V)
    (h : ∀ x y, Admissible r (assemble s (A x) (B y)))
    (hs : ∀ x y, shift L (assemble s (A x) (B y))) :
    (Matrix.of fun x y => (Nat.card (pairWords L r (assemble s (A x) (B y))) : ℝ)).rank ≤
      (Fintype.card V - 1).choose (chosen s).card := by
  simp_rw [fun x y => pair_card hl r (hs x y)]
  exact inventory_rank hr A B h

end
end Orientation
#print axioms Orientation.pair_card
#print axioms Orientation.triple_rank
