import Counting.Complements.PieceGraph
import Counting.Complements.PieceSum

namespace Pieces.Config
open Orientation Adjacency ComplementPairs.Stage Finset
noncomputable section
variable (C : Config)

lemma member {w : List ℕ} (hw : w ∈ C.words) (b : Bool) :
    part b (C.log w) ∈ C.pool (C.profile (C.log w)) b := by
  classical
  unfold pool
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,by simp⟩,rfl⟩)

lemma unique {w : List ℕ} (hw : w ∈ C.words) :
    ∃! t : Σ d, C.X d × C.Y d, C.fibre t.1 t.2.1 t.2.2 w := by
  refine ⟨⟨C.profile (C.log w),⟨_,C.member hw false⟩,⟨_,C.member hw true⟩⟩,?_,?_⟩
  · change C.log w = blend (part true (C.log w)) (part false (C.log w))
    funext e
    cases he : side e.1 <;> simp [part,blend,he]
  · rintro ⟨d,x,y⟩ ht
    change C.log w = C.mix d x y at ht
    have hd : C.profile (C.log w) = d := by rw [ht,C.mix_profile]
    subst d
    apply congrArg (Sigma.mk (C.profile (C.log w)))
    apply Prod.ext <;> apply Subtype.ext
    · exact (C.projections _ x y).1.symm.trans (congrArg (part false) ht.symm)
    · exact (C.projections _ x y).2.symm.trans (congrArg (part true) ht.symm)

lemma recover (d : C.Index) (x : C.X d) (y : C.Y d) (w : List ℕ)
    (hf : C.fibre d x y w) :
    w ∈ C.words ∧ tailRows C.T C.c C.h w = C.remaining d x.val ∧
      earlyCells C.T C.c C.h w = C.partialRows y.val := by
  change C.log w = C.mix d x y at hf
  have hw : w ∈ C.words := by
    obtain ⟨u,hu,v,hv,_,_,he⟩ := C.from_words d x y
    exact (mem_validWords_iff _ C.hs w).mpr
      ⟨mix_perm (C.valid hu).1 (C.valid hv).1 (hf.trans he),
        mix_legal C.hc (C.valid hu).2 (C.valid hv).2 (hf.trans he)⟩
  rw [C.read_late hw,C.read_early hw,hf,C.mix_profile,
    (C.projections d x y).1,(C.projections d x y).2]
  exact ⟨hw,rfl,rfl⟩

def rightValue (F : ArrayTest) (d : C.Index) (x : C.X d) :=
  F (C.remaining d x.val)

def leftValue (G : ArrayTest) (d : C.Index) (y : C.Y d) :=
  G (C.partialRows y.val) / C.words.length

theorem expectation (F G : ArrayTest) :
    avg C.words (fun w => F (tailRows C.T C.c C.h w) * G (earlyCells C.T C.c C.h w)) =
    ∑ d, (C.graph d).total (C.rightValue F d) (C.leftValue G d) := by
  unfold avg
  have hn : C.words.Nodup := nodup_validWords _ _
  rw [sum_fibres (D:=C.Index) (X:=C.X) (Y:=C.Y) C.words hn C.fibre
    (fun w => F (tailRows C.T C.c C.h w) * G (earlyCells C.T C.c C.h w))
    (fun d x y => C.rightValue F d x * G (C.partialRows y.val))
    (fun _ hw => C.unique hw) (by
      intro d x y w hf
      obtain ⟨hw,hr,hl⟩ := C.recover d x y w hf
      exact ⟨hw,by simp only [hr,hl,rightValue]⟩)]
  rw [sum_div]
  apply sum_congr rfl
  intro d _
  unfold Join.total
  rw [sum_div]
  apply sum_congr rfl
  intro x _
  rw [sum_div]
  apply sum_congr rfl
  intro y _
  rw [C.count]
  simp only [leftValue,graph,mul_div_assoc]

end
end Pieces.Config
#print axioms Pieces.Config.expectation
