import Counting.Complements.PiecePools
import Counting.Complements.PieceActive

namespace Pieces.Config
open Orientation Adjacency Finset
noncomputable section

variable (C : Config) (d : C.Index)

def active (i : Node C.h) := 0 < C.freq d i
instance : DecidablePred (C.active d) := fun i => Nat.decLt 0 (C.freq d i)
abbrev V := {i // C.active d i}

def r : C.V d := ⟨none, Nat.zero_lt_one⟩
def mask (i : C.V d) := !side i.val

lemma active_arc (x : C.X d) (y : C.Y d) (i j : Node C.h)
    (hn : table (C.mix d x y) i j ≠ 0) : C.active d i ∧ C.active d j := by
  unfold active
  rw [← C.out_mix d x y i,← C.in_mix d x y j]
  exact ⟨lt_of_lt_of_le (Nat.pos_of_ne_zero hn)
    (single_le_sum (f:=table (C.mix d x y) i) (fun _ _ => Nat.zero_le _) (mem_univ j)),
    lt_of_lt_of_le (Nat.pos_of_ne_zero hn)
      (single_le_sum (f:=fun k => table (C.mix d x y) k j)
      (fun _ _ => Nat.zero_le _) (mem_univ i))⟩

lemma sum_active (f : Node C.h → ℕ) (he : ∀ i, f i ≠ 0 → C.active d i) :
    ∑ i : C.V d, f i.val = ∑ i, f i := by
  rw [← Finset.sum_subtype (univ.filter (C.active d)) (p:=C.active d) (by simp) f]
  apply sum_subset (subset_univ _)
  intro i _ hi
  by_contra h
  exact hi (mem_filter.mpr ⟨mem_univ _,he i h⟩)

def matrix (D : Book C.h) := trim (C.active d) (table D)

lemma matrix_mix (x : C.X d) (y : C.Y d) :
    assemble (C.mask d) (C.matrix d x.val) (C.matrix d y.val) =
      C.matrix d (C.mix d x y) := by
  funext i j
  cases he : side i.val <;> simp [assemble,mask,matrix,trim,table,mix,blend,he]

lemma admissible (x : C.X d) (y : C.Y d) :
    Admissible (C.r d) (C.matrix d (C.mix d x y)) := by
  let M := table (C.mix d x y)
  have ho (i : C.V d) : ∑ j : C.V d, M i.val j.val = C.freq d i.val :=
    (C.sum_active d (M i.val) (fun j hj => (C.active_arc d x y i.val j hj).2)).trans
      (C.out_mix d x y i.val)
  have hi (j : C.V d) : ∑ i : C.V d, M i.val j.val = C.freq d j.val :=
    (C.sum_active d (fun i => M i j.val) (fun i hi => (C.active_arc d x y i j.val hi).1)).trans
      (C.in_mix d x y j.val)
  exact ⟨fun i => (ho i).trans (hi i).symm,fun i => (ho i).symm ▸
    (show 0 < C.freq d i.val from i.property),ho (C.r d)⟩

def graph : Join where
  V := C.V d
  X := C.X d
  Y := C.Y d
  s := C.mask d
  r := C.r d
  root := rfl
  A := fun x => C.matrix d x.val
  B := fun y => C.matrix d y.val
  ok := fun x y => by rw [C.matrix_mix]; exact C.admissible d x y

lemma graph_size : Fintype.card (C.graph d).V ≤ 2*(C.h+1)+1 := by
  have he : Fintype.card (Node C.h) = 2*(C.h+1)+1 := by simp [Node,Port]
  rw [← he]
  exact Fintype.card_le_of_injective (fun x : C.V d => x.val) Subtype.val_injective

def fibre (x : C.X d) (y : C.Y d) (w : List ℕ) := C.log w = C.mix d x y

lemma count (x : C.X d) (y : C.Y d) :
    Nat.card {w // C.fibre d x y w} = Nat.card (inventory (C.r d)
      (assemble (C.mask d) (C.matrix d x.val) (C.matrix d y.val))) := by
  rw [C.matrix_mix]
  have hc : compatible (color C.T C.c) (top C.T C.c C.h) (bot C.T C.c C.h)
      (C.mix d x y) := by
    obtain ⟨u,_,v,_,_,_,he⟩ := C.from_words d x y
    rw [he]
    exact mix_all (local_book _ _ _ u) (local_book _ _ _ v)
  have hr : degree (C.mix d x y) none = 1 := C.out_mix d x y none
  exact (fibre_count _ _ _ _ hc hr).trans
    (trim_count _ _ _ (C.r d).property (C.active_arc d x y))

end
end Pieces.Config
#print axioms Pieces.Config.count
#print axioms Pieces.Config.graph_size
