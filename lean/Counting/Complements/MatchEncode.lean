import Counting.Complements.MatchStock
import Counting.Complements.MatchAssemble
import Counting.Complements.MatchUnique
import Counting.Complements.MatchReorder
import Counting.Complements.BandAccept
import Counting.Complements.MatchTally

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open Adjacency Greedy ComplementPairs.Stage.Threshold
namespace Cut
variable {T i a b : ℕ} {A w : Word} {C : List Word}

abbrev Population (K t : ℕ) := ↥(screened K t).toFinset

variable {K t : ℕ}

lemma admitted : w ∈ (screened K t).toFinset ↔
    w ∈ validWords (K+2) (gaps K t) ∧ (segSums w).count (K+2) ≤ K+1 := by
  simp [screened,passing]

lemma valid (u : Population K t) : u.val ∈ validWords (K+2) (gaps K t) :=
  (admitted.mp u.property).1

lemma exists_layout (i : ℕ) (u : Population K t) :
    ∃ A C, Layout (K+2) i (K+4) A C (u.val++[K+4]) :=
  parse (by unfold late; omega) u.val ((pad_ok _ _).mpr
    (((mem_validWords_iff _ (sorted K t) _).mp (valid u)).2))

def anchors (i : ℕ) (u : Population K t) := (exists_layout i u).choose
def parts (i : ℕ) (u : Population K t) := (exists_layout i u).choose_spec.choose

lemma spec (i : ℕ) (u : Population K t) :
    Layout (K+2) i (K+4) (anchors i u) (parts i u) (u.val++[K+4]) :=
  (exists_layout i u).choose_spec.choose_spec

def matrix (i : ℕ) (u : Population K t) :=
  (flags (K+2) i (ports (K+2) i (K+4) (anchors i u)) (parts i u)
    (ports_length (spec i u))).board

lemma movable (hi : 2*i ≤ K+2) (p : ∀ n, Shuffle n) (u : Population K t) :
    ∃ v : Population K t, Layout (K+2) i (K+4) (anchors i u)
      (reorder (parts i u) p) (v.val++[K+4]) := by
  have h := spec i u
  have e := reorder_perm (parts i u) p
  obtain ⟨v,g⟩ := rebuild h e
  obtain ⟨l,rfl⟩ := ends h g
  obtain ⟨ha,hp⟩ := assembled hi h g e
  have hv : l ∈ validWords (K+2) (gaps K t) := by
    rw [mem_validWords_iff _ (sorted K t)]
    exact ⟨((List.perm_append_right_iff _).mp hp).trans
      (((mem_validWords_iff _ (sorted K t) _).mp (valid u)).1), (pad_ok _ _).mp ha⟩
  refine ⟨⟨l,admitted.mpr ⟨hv,?_⟩⟩,g⟩
  rw [(stock_counts hv).1,(preserved hi h g e).1,← (stock_counts (valid u)).1]
  exact (admitted.mp u.property).2

def move (hi : 2*i ≤ K+2) (p : ∀ n, Shuffle n) (u : Population K t) :=
  (movable hi p u).choose

lemma transition (hi : 2*i ≤ K+2) (p : ∀ n, Shuffle n) (u : Population K t) :
    anchors i (move hi p u) = anchors i u ∧
    parts i (move hi p u) = reorder (parts i u) p :=
  parse_unique (spec i (move hi p u)) (movable hi p u).choose_spec rfl

lemma inverse (hi : 2*i ≤ K+2) (p : ∀ n, Shuffle n) (u : Population K t) :
    move hi (fun n => (p n).symm) (move hi p u) = u := by
  have h := (movable hi (fun n => (p n).symm) (move hi p u)).choose_spec
  change Layout (K+2) i (K+4) (anchors i (move hi p u))
    (reorder (parts i (move hi p u)) (fun n => (p n).symm))
    ((move hi (fun n => (p n).symm) (move hi p u)).val++[K+4]) at h
  rw [(transition hi p u).1,(transition hi p u).2,reorder_inv] at h
  exact Subtype.ext (List.append_cancel_right (write_unique h (spec i u)))

def shuffleEquiv (hi : 2*i ≤ K+2) (p : ∀ n, Shuffle n) :
    Population K t ≃ Population K t where
  toFun := move hi p
  invFun := move hi (fun n => (p n).symm)
  left_inv := inverse hi p
  right_inv := inverse hi (fun n => (p n).symm)

lemma scores (hi : 2*i ≤ K+2) (p : ∀ n, Shuffle n) (u : Population K t) :
    boundary (K+2) i (move hi p u).val = score (matrix i u).A (p _) ∧
    statistic K (move hi p u).val =
      statistic K u.val - boundary (K+2) i u.val + score (matrix i u).A (p _) := by
  have g : Layout (K+2) i (K+4) (anchors i u) (reorder (parts i u) p)
      ((move hi p u).val++[K+4]) := (movable hi p u).choose_spec
  have e : boundary (K+2) i (move hi p u).val = score (matrix i u).A (p _) := by
    rw [← contact_count hi,contacts hi (by unfold late; omega) g,
      reorder_score _ _ (ports_length (spec i u))]
    rfl
  refine ⟨e,?_⟩
  rw [(stock_counts (valid (move hi p u))).2,(stock_counts (valid u)).2,
    (preserved hi (spec i u) g (reorder_perm _ p)).2,e]
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.inverse
#print axioms SlotMatch.Cut.scores
