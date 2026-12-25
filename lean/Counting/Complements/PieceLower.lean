import Counting.Complements.PieceRank
import Counting.Complements.RunTests
import Counting.Complements.RunAdjacent

namespace RunContacts
open Adjacency ComplementPairs.Stage Pieces
noncomputable section
variable {h n : ℕ}

open scoped Classical in
def prefixTest (x : Box h n) : ArrayTest := fun r =>
  if ∀ i : Fin h, r (p h) i.val = 2*(x i).val then 1 else 0

open scoped Classical in
def suffixTest (y : Box h n) : ArrayTest := fun r =>
  if ∀ i : Fin h, r (c h) (i.val+1) = 2*(n-(y i).val) then 1 else 0

open scoped Classical in
lemma factor (x y : Box h n) (w : List ℕ) :
    suffixTest y (tailRows (T h) (c h) h w) * prefixTest x (earlyCells (T h) (c h) h w) =
      if tests (L h) (R h) x y w then 1 else 0 := by
  have hp : p h < c h := by unfold p c; omega
  have hi (i : Fin h) : i.val ≤ h := by omega
  have hk (i : Fin h) : i.val+1 ≤ h := by omega
  simp only [suffixTest,prefixTest,earlyCells,tailRows,tests,L,R,hp,hi,hk,
    le_refl,and_self,if_true,forall_and]
  split_ifs <;> first | norm_num; done | tauto

def sortedStock (d n : ℕ) := (stock d n).mergeSort (fun a b => decide (a ≤ b))

lemma sorted (d n : ℕ) : (sortedStock d n).Pairwise (· ≤ ·) := by
  simpa [sortedStock] using
    List.sorted_mergeSort (le:=fun a b : ℕ => decide (a ≤ b))
      (by simp; intros; omega) (by simp; intros; omega) (stock d n)

lemma equivalent (w : List ℕ) :
    w ∈ validWords (T d) (sortedStock d n) ↔ w ∈ family d n := by
  rw [mem_validWords_iff _ (sorted d n),mem]
  have hp : (sortedStock d n).Perm (stock d n) := List.mergeSort_perm _ _
  exact and_congr ⟨fun h => h.trans hp,fun h => h.trans hp.symm⟩ Iff.rfl


theorem normalized (h n : ℕ) :
    (sortedStock h n).length = 8*(h*n)+1 ∧
    (sortedStock h n).Pairwise (· ≤ ·) ∧ (∀ z ∈ sortedStock h n, 0 < z) ∧
    0 < (validWords (T h) (sortedStock h n)).length ∧
    (Matrix.of fun x y : Box h n => avg (validWords (T h) (sortedStock h n))
      (fun w => suffixTest y (tailRows (T h) (c h) h w) *
        prefixTest x (earlyCells (T h) (c h) h w))).rank = (n+1)^h := by
  classical
  have hp : (sortedStock h n).Perm (stock h n) := List.mergeSort_perm _ _
  obtain ⟨hs,hpos,⟨w,hw⟩,_⟩ := adjacent_rank h n
  refine ⟨hp.length_eq.trans hs, sorted h n,fun z hz => hpos z (hp.mem_iff.mp hz),
    List.length_pos_of_mem ((equivalent w).mpr hw),?_⟩
  let M := Matrix.of fun x y : Box h n => avg (validWords (T h) (sortedStock h n))
    (fun w => suffixTest y (tailRows (T h) (c h) h w) * prefixTest x (earlyCells (T h) (c h) h w))
  have he (x y : Box h n) : M x y ≠ 0 ↔ ∃ w ∈ family h n, tests (L h) (R h) x y w := by
    simp only [M,Matrix.of_apply,factor,EarlyRank.nonzero,equivalent]
  have hd (x : Box h n) : M x x ≠ 0 :=
    (he x x).mpr ⟨word x (allIdx h n),(mem _ _ _).mpr ⟨same _ _ _,valid _ _⟩,
      fun i => (rows x i).2⟩
  have ht : ∀ x y, M x y ≠ 0 → x ≤ y := by
    intro x y hxy i
    obtain ⟨u,hu,hf⟩ := (he x y).mp hxy
    obtain ⟨ha,hb⟩ := hf i
    have hh := capacity u i
    have hs : (stock h n).count (high i) = n := (rows (fun _ => 0 : Box h n) i).1
    rw [((mem _ _ _).mp hu).1.count_eq,hs] at hh
    change (x i).val ≤ (y i).val
    omega
  simpa using grid_rank M hd ht

end
end RunContacts
#print axioms RunContacts.normalized
