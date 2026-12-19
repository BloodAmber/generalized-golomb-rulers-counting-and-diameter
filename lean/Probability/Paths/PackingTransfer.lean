import Probability.Paths.SlotLabels
import Probability.Paths.ArcPacking

noncomputable section
open Classical Finset ArcPacking DisjointArcs
namespace TourFiber.Network
variable {m r : ℕ} [NeZero m] {V C O I X : Type}
variable (N : Network (ZMod m) O I V C)
variable (L : X → ℕ) (x y : ∀ t, Fin (L t) → V)

def tails (t : Fin r → X) (u : U (L ∘ t)) := x (t u.1) u.2

abbrev OnWord (w : ZMod m → V) (t : Fin r → X) :=
  N.Occurs w (tails L x t) (tails L y t) (a (L ∘ t)) (b (L ∘ t))

abbrev Matched (s : N.Experiment) (t : Fin r → X) :=
  {l : N.Labels (tails L x t) (tails L y t) //
    N.Matches (N.toTrace (a (L ∘ t)) (b (L ∘ t)) l) s}

theorem packing_to_labels [Fintype X] [Fintype O] [Fintype I]
    (hnext : ∀ p, N.next p = p + 1)
    (pos : ∀ t, 1 ≤ L t)
    {s : N.Experiment} {w : ZMod m → V} (reads : N.Reads w s)
    (H : Finset (ZMod m)) (len : ZMod m → ℕ)
    (h : ∀ p ∈ H, 1 ≤ len p ∧ len p ≤ m)
    (cover : ∀ p ∈ H, ∃ t, len p = L t ∧
      ∀ k : Fin (L t), w (p + k.val) = x t k ∧ w (p + k.val + 1) = y t k)
    (r : ℕ) :
    (disjointTuples H len r).card ≤
      ∑ t : Fin r → X, Nat.card (N.Matched L x y s t) := by
  let F := ↥(disjointTuples H len r)
  have mem (f : F) (i) : f.val i ∈ H := (mem_disjointTuples.mp f.property).1 i
  choose t ht using fun (f : F) i => cover _ (mem f i)
  let occ (f : F) : N.OnWord L x y w (t f) :=
    ⟨positionsOfLen f.property h (L := L ∘ t f) (fun i => (ht f i).1),
      fun u => ((ht f u.1).2 u.2).1,
      fun u => by rw [hnext]; exact ((ht f u.1).2 u.2).2,
      fun d => by rw [hnext]; exact positionsOfLen_step _ _ _ d⟩
  let encode : F → Σ t : Fin r → X, N.OnWord L x y w t := fun f => ⟨t f,occ f⟩
  let decode : (Σ t : Fin r → X, N.OnWord L x y w t) → (Fin r → ZMod m) :=
    fun z => recoverStarts (L := L ∘ z.1) (fun i => pos _) z.2.val
  have recovery (f : F) : decode (encode f) = f.val := by
    funext i
    change f.val i + ((0 : ℕ) : ZMod m) = _
    simp
  have inj : Function.Injective encode := fun f g e => Subtype.ext
    ((recovery f).symm.trans ((congrArg decode e).trans (recovery g)))
  have hc := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_sigma] at hc
  rw [← Fintype.card_coe]
  refine hc.trans (sum_le_sum fun t _ => ?_)
  rw [← Nat.card_eq_fintype_card]
  exact N.occurrences_le reads _ _ _ _

#print axioms packing_to_labels
end TourFiber.Network
