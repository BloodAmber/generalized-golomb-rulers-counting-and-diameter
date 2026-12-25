import Counting.Relative.BlockEntropy

namespace RulerInterval.Relative.Fine
open Greedy Marks Layers Finset Real

theorem block_count {K n w a H m : ℕ} (hk : 1 ≤ K) (hw : 0 < w) (hh : a + H ≤ w)
    (hc : ∀ A ∈ sets n lmCap, A.card < n/w*(m+1)) :
    (intervals n : ℝ) ≤ n * (total H (n-a) * exp ((m:ℝ)*log K + w/(K:ℝ))) := by
  let F := sets (n-a) (capTo (n-a) H)
  let E (t : ℕ) := Ico t (t+w)
  let G (t : ℕ) := (E t).powerset.filter fun A => A.card ≤ m
  let V (t : ℕ) := (F ×ˢ G t).image fun z => z.1.image (liftCut t a) ∪ z.2
  have sub : sets n lmCap ⊆ (range n).biUnion V := by
    intro A ha
    obtain ⟨t,ht,hu,hs⟩ := block_pick A hw (hc A ha)
    obtain ⟨B,hb,he⟩ := block_cut ha hh hu
    refine mem_biUnion.mpr ⟨t,mem_range.mpr ht,mem_image.mpr
      ⟨(B,A.filter fun x => t ≤ x ∧ x < t+w),mem_product.mpr
        ⟨hb,mem_filter.mpr ⟨mem_powerset.mpr ?_,hs⟩⟩,he⟩⟩
    exact fun x hx => mem_Ico.mpr (mem_filter.mp hx).2
  have hu := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card sub).trans card_biUnion_le)
  rw [Nat.cast_sum] at hu
  apply hu.trans
  refine le_trans (b := ∑ _t ∈ range n, (total H (n-a):ℝ) *
    exp ((m:ℝ)*log K + w/(K:ℝ))) (sum_le_sum fun t _ => ?_) ?_
  · have hv : (V t).card ≤ F.card * (G t).card := card_image_le.trans (card_product _ _).le
    have h := Nat.cast_le (α:=ℝ) |>.mpr hv
    rw [Nat.cast_mul,show F.card = total H (n-a) from interval_transfer _ _] at h
    have hg := block_entropy (E t) m hk
    rw [show (E t).card = w by simp [E]] at hg
    exact h.trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))
  · simp

end RulerInterval.Relative.Fine
