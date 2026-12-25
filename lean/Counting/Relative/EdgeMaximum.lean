import Counting.Relative.EdgeCompact

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open Layers Marks MarkTilt
variable {r : ℕ → ℕ} {ε : ℝ}

def topIndex (n : ℕ) := Critical.maximum lmCap n - 2

lemma max_span {n : ℕ} (hn : 2 ≤ Critical.maximum lmCap n) :
    LMTransfer.firstSpan (topIndex n+1) < n := by
  obtain ⟨A,ha,hc⟩ := Critical.attained lmCap n
  have he : A.Nonempty := card_pos.mp (by omega)
  have hx : A ∈ LMTransfer.nonemptySets n := mem_filter.mpr ⟨ha,he⟩
  have ht := (LMTransfer.propertiesFor (P:=fun l => ∀ d, l.count d ≤ lmCap d)
    (LMTransfer.full_spec n) LMTransfer.full_words hx).1
  have hm : (code A).2.length = topIndex n+1 := by
    have := code_size he
    unfold topIndex
    omega
  have h : 0 < LMTransfer.N (topIndex n+1) (code A).2.sum := by
    have hf := LMTransfer.fiber n (code A).1 (topIndex n+1) (code A).2.sum
    rw [if_pos ht] at hf
    rw [← hf]
    exact card_pos.mpr ⟨A,mem_filter.mpr ⟨hx,by simp [LMTransfer.index,hm]⟩⟩
  by_contra! hbad
  change n ≤ LMTransfer.firstSpan (topIndex n+1) at hbad
  exact h.ne' ((LMTransfer.firstSpan_spec (topIndex n+1)).2 (code A).2.sum (by omega))

lemma max_eventually : ∀ᶠ n in atTop, 2 ≤ Critical.maximum lmCap n := by
  filter_upwards [eventually_gt_atTop (LMTransfer.firstSpan 1)] with n hn
  obtain ⟨A,ha⟩ := card_pos.mp ((LMTransfer.firstSpan_spec 1).1.trans_le (fixed_upper hn 1))
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  exact (show 2 ≤ A.card by omega).trans (le_sup (f:=Finset.card) ha)

lemma top_depth : Tendsto (fun n => depthAt n (topIndex n)) atTop (𝓝 0) := by
  have hu := Critical.maximum_limit linear_profile
  rw [neg_zero,zero_div] at hu
  apply hu.congr'
  filter_upwards [max_eventually] with n hn
  rw [depthAt,topIndex,Nat.sub_add_cancel hn]

theorem max_count (b : Bool) :
    Tendsto (fun S => score (S+1) (cell b (Critical.maximum lmCap (S+1)-1) S)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto (fun S : ℕ => S+1) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [ht.eventually (edge_joint top_depth he),ht.eventually max_eventually,
    final_span] with S h hm hs
  have hfeas : LMTransfer.firstSpan (topIndex (S+1)+1) ≤ S := Nat.le_of_lt_succ (max_span hm)
  rw [Real.dist_eq,sub_zero,show Critical.maximum lmCap (S+1)-1 = topIndex (S+1)+1 by
    unfold topIndex; omega]
  exact (h S hs hfeas b).2.1

theorem max_fraction (b : Bool) :
    Tendsto (fun S => log ((cell b (Critical.maximum lmCap (S+1)-1) S:ℝ)/pop b S) /
      loss (layer 1 (S+1))) atTop (𝓝 (-(π^2/6))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht : Tendsto (fun S : ℕ => S+1) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  filter_upwards [ht.eventually (edge_joint top_depth he),ht.eventually max_eventually,
    final_span] with S h hm hs
  have hfeas : LMTransfer.firstSpan (topIndex (S+1)+1) ≤ S := Nat.le_of_lt_succ (max_span hm)
  rw [Real.dist_eq,sub_neg_eq_add,show Critical.maximum lmCap (S+1)-1 = topIndex (S+1)+1 by
    unfold topIndex; omega]
  exact (h S hs hfeas b).2.2

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.max_fraction
#print axioms RulerInterval.Relative.Fine.max_count
