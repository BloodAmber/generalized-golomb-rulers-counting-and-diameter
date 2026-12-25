import Counting.Complements.PieceProfile

namespace Pieces.Config
open Orientation Adjacency Finset
noncomputable section

variable (C : Config) (d : C.Index)

open scoped Classical in
def pool (b : Bool) : Finset (Book C.h) :=
  ((C.words.filter fun w => decide (C.profile (C.log w) = d)).map
    (fun w => part b (C.log w))).toFinset

abbrev X := ↥(C.pool d false)
abbrev Y := ↥(C.pool d true)

def mix (x : C.X d) (y : C.Y d) := blend y.val x.val

lemma source {b : Bool} (D : C.pool d b) :
    ∃ w ∈ C.words, C.profile (C.log w) = d ∧ part b (C.log w) = D.val := by
  classical
  have he := D.property
  simp only [pool,List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq] at he
  obtain ⟨w,⟨hw,hp⟩,he⟩ := he
  exact ⟨w,hw,hp,he⟩

lemma from_words (x : C.X d) (y : C.Y d) :
    ∃ u ∈ C.words, ∃ v ∈ C.words, C.profile (C.log u) = d ∧ C.profile (C.log v) = d ∧
      C.mix d x y = blend (C.log u) (C.log v) := by
  obtain ⟨u,hu,h1,h2⟩ := C.source d y
  obtain ⟨v,hv,h3,h4⟩ := C.source d x
  refine ⟨u,hu,v,hv,h1,h3,?_⟩
  unfold mix
  rw [← h2,← h4]
  funext e
  cases he : side e.1 <;> simp [part,blend,he]

lemma out_mix (x : C.X d) (y : C.Y d) (i : Node C.h) :
    degree (C.mix d x y) i = C.freq d i := by
  obtain ⟨u,hu,v,hv,h1,h2,he⟩ := C.from_words d x y
  have ha := C.degrees hu i
  have hb := C.degrees hv i
  rw [h1] at ha
  rw [h2] at hb
  rw [he]
  cases hi : side i
  · simpa [degree,table,blend,hi] using hb
  simpa [degree,table,blend,hi] using ha

lemma in_mix (x : C.X d) (y : C.Y d) (i : Node C.h) :
    ∑ j, table (C.mix d x y) j i = C.freq d i := by
  obtain ⟨u,hu,v,hv,h1,h2,he⟩ := C.from_words d x y
  have hc (j : Node C.h) (w : List ℕ) (h : (C.log w (j,i)) ≠ []) :
      side j = (if i = none then true else !side i) := by
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h
    have hs : Ok C.T C.c j i l := local_book C.T C.c C.h w (j,i) l hl
    split
    next h => subst i; exact hs.stop
    next h => exact change_side h hs
  let b := if i = none then true else !side i
  have hj (j : Node C.h) : table (C.mix d x y) j i =
      if b then table (C.log u) j i else table (C.log v) j i := by
    rw [he]
    by_cases h : side j = b
    · simp only [table,blend,h]; split <;> rfl
    have hz (w : List ℕ) : C.log w (j,i) = [] :=
      Classical.byContradiction fun h' => h (hc j w h')
    simp [table,blend,ite_apply,hz]
  simp_rw [hj]
  cases b
  · simp only [Bool.false_eq_true,if_false]
    exact (balance _ _ _ v i).symm.trans ((C.degrees hv i).trans (by rw [h2]))
  · simp only [if_true]
    exact (balance _ _ _ u i).symm.trans ((C.degrees hu i).trans (by rw [h1]))

lemma mix_profile (x : C.X d) (y : C.Y d) :
    C.profile (C.mix d x y) = d := by
  obtain ⟨u,hu,v,hv,h1,_,he⟩ := C.from_words d x y
  apply Prod.ext
  · funext i
    change C.clamp (degree _ _) = d.1 i
    rw [C.out_mix]
    exact Fin.ext (Nat.min_eq_left (Nat.lt_succ_iff.mp (d.1 i).isLt))
  · rw [he]
    simp only [profile,(mix_part _ _).1]
    exact congrArg Prod.snd h1

lemma projections (x : C.X d) (y : C.Y d) :
    part false (C.mix d x y) = x.val ∧ part true (C.mix d x y) = y.val := by
  obtain ⟨u,_,_,hu⟩ := C.source d y
  obtain ⟨v,_,_,hv⟩ := C.source d x
  unfold mix
  rw [← hu,← hv]
  constructor <;> funext e <;> cases he : side e.1 <;> simp [blend,part,he]

end
end Pieces.Config
#print axioms Pieces.Config.out_mix
#print axioms Pieces.Config.in_mix
#print axioms Pieces.Config.mix_profile
