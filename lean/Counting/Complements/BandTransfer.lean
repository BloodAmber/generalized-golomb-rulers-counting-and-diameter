import Counting.Complements.BandBlocks
import Counting.Complements.BandAccept
import Counting.Complements.SteinLimit

namespace ComplementPairs.Stage.Threshold
open Adjacency Greedy Finset Real
noncomputable section

open Filter Topology

def regular (K : ℕ) : Prop := 2 ≤ K ∧ 8*amp*err K ≤ √(K:ℝ) ∧
    16*amp^2*err K/(radius*√(K:ℝ)) ≤ 1/2

theorem eventually_regular : ∀ᶠ K in atTop, regular K := by
  have h := (err_limit.const_mul (8*amp)).eventually (gt_mem_nhds (show 8*amp*0 < 1 by simp))
  have g := err_limit.const_mul (16*amp^2/radius)
  rw [mul_zero] at g
  filter_upwards [eventually_ge_atTop 2,h,g.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with K hk hd ge
  refine ⟨hk,?_,?_⟩
  · rw [← div_le_one (by positivity : 0 < √(K:ℝ)),mul_div_assoc]
    exact le_of_lt hd
  · rw [← div_mul_div_comm]
    exact le_of_lt ge

theorem screened_blocks {K t : ℕ} (hk : regular K) (ht : t ≤ K)
    (S : Finset ℕ) (l : ℕ → ℕ) (F : ℕ → ArrayTest)
    (hr : ∀ i ∈ S, l i ≤ i ∧ i ≤ (K+2)/2)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → i < l j)
    (hf : ∀ i ∈ S, ∀ A, 0 ≤ F i A) :
    avg (screened K t) (fun w => ∏ i ∈ S, localTest (K+2) l F i w) ≤
      2*√(min K (K+1-t) : ℕ)/radius *
      ∏ i ∈ S, biased (K+2) (gaps K t) (biasPoint K t) (localTest (K+2) l F i) := by
  have h := hk.1
  have hb : 0 < min K (K+1-t) := by omega
  have hz : 0 < biasPoint K t := by unfold biasPoint; positivity
  rw [← biased_blocks (sorted K t) (greedyList_pos _ _ _) (proposals_pos K t) hz S l F hr hd]
  exact screened_bound h ht hk.2.1 hk.2.2 _ (fun w => prod_nonneg fun i hi => hf i hi _)

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.eventually_regular
#print axioms ComplementPairs.Stage.Threshold.screened_blocks
