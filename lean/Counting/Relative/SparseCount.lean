import Counting.Relative.SparseCut
import Counting.Relative.SparsePick
import Counting.Relative.SparsePad

namespace RulerInterval.Relative.Fine
open Greedy Finset Marks Layers Deletion

theorem sparse_count {n a H m : ℕ} (hh : H < a)
    (hc : ∀ A ∈ sets n lmCap, A.card < n / (2*a) * (m+1)) :
    intervals n ≤ n * total H (n-a) * (n+1)^m := by
  let F := sets (n-a) (capTo (n-a) H)
  let V := (range n).biUnion fun t => F.image fun B => B.image (liftCut t a)
  have hv : V.card ≤ n * total H (n-a) := by
    apply card_biUnion_le.trans
    rw [← interval_transfer]
    exact le_trans (sum_le_sum fun _ _ => card_image_le) (by simp [F])
  apply le_trans _ (Nat.mul_le_mul_right _ hv)
  unfold intervals
  apply compare_families (fun _ ha => (Deletion.valid.mp ha).1)
  intro A ha
  obtain ⟨t,ht,hu,hs⟩ := block_pick A (by omega) (hc A ha)
  obtain ⟨B,hb,he⟩ := block_cut (a:=a) (H:=H) ha (by omega) hu
  refine ⟨_,mem_biUnion.mpr ⟨t,mem_range.mpr ht,mem_image.mpr ⟨B,hb,rfl⟩⟩,?_,?_⟩
  · exact union_subset_iff.mp (le_of_eq he) |>.1
  · exact (congrArg Finset.card he.symm).le.trans
      ((card_union_le _ _).trans (Nat.add_le_add_left hs _))

end RulerInterval.Relative.Fine
