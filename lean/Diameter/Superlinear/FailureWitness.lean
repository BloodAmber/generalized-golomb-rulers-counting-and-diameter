import Diameter.Superlinear.FullWindows
import Diameter.Superlinear.ReserveCost
import Diameter.Superlinear.LayerReduction

open Classical ExactRuler Filter RulerScaling Adjacency Greedy Saturation
namespace Superlinear
noncomputable section

def breach (n : ℕ) (b : ℕ → ℝ) (e W : ℝ) (g : List ℕ) (d : ℕ) : Prop :=
  (d < 2*(n+2) ∧ shortCost (n+2) b (d-(n+2)) + e/2*W < (fullWindows d g:ℝ)) ∨
  (2*(n+2) ≤ d ∧ 2*((1+e)*W) + e/2*W < ((segSums g).count d:ℝ))

theorem failure_witness {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ v, Usable f n v →
      let b := fun i => (stock f n v i:ℝ)
      let W := c*(n:ℝ)^p
      PeakBound n b ((1+e)*W) ((p-1)/4) ∧
      ∀ g ∈ failed f n v, ∃ d, n+2 ≤ d ∧
        d ≤ (inventoryList (stock f n v) (n+1)).sum ∧ breach n b e W g d := by
  obtain ⟨e,he,hs,h⟩ := distance_slack (f:=fun i => (f i:ℝ)) hp hc hf
  refine ⟨e,he,hs,?_⟩
  filter_upwards [h,reserve_cost hp hc he (f 1),eventually_ge_atTop 1] with n hq hr hn
  intro v hv b W
  obtain ⟨q,hshort,hlong⟩ := hq b (thick hn hv) (by intros; unfold b; positivity)
  refine ⟨q,?_⟩
  intro g hg
  rw [failed,List.mem_filter,candidates,mem_validWords_iff _ (inventoryList_sorted _ _),
    failure,decide_eq_true_eq] at hg
  obtain ⟨⟨hperm,ha⟩,hbad⟩ := hg
  unfold Reserve at hbad
  push_neg at hbad
  obtain ⟨d,hd,hfail⟩ := hbad
  have hx : (f d:ℝ) < ((segSums g).count d:ℝ) + ((n:ℝ)+2)*f 1 := by exact_mod_cast hfail
  change _ ≤ e/2*W at hr
  have hw : 0 ≤ e*W := by unfold W; positivity
  have hlow := hshort (d-(n+2))
  rw [Nat.add_sub_of_le hd] at hlow
  change shortCost (n+2) b (d-(n+2)) + e*W ≤ (f d:ℝ) at hlow
  have hnn : 0 ≤ shortCost (n+2) b (d-(n+2)) := by
    have r := q.regular (by intros; unfold b; positivity)
    have ht {i : ℕ} := transitionKernel_nonneg r.size r.nn r.pos r.strict (i:=i)
    unfold shortCost hit
    apply add_nonneg
    · refine Finset.sum_nonneg fun x hx' => mul_nonneg (r.nn _ (Finset.mem_Icc.mp hx').1
        (Finset.mem_Icc.mp hx').2) (Finset.sum_nonneg fun z _ => ?_)
      split
      · exact ht (Finset.mem_Icc.mp hx').1 (Finset.mem_Icc.mp hx').2 z
      · exact le_rfl
    · refine Finset.sum_nonneg fun x hx' => Finset.sum_nonneg fun y hy =>
        mul_nonneg (mul_nonneg (r.nn _ (Finset.mem_Icc.mp hx').1 (Finset.mem_Icc.mp hx').2)
          (ht (Finset.mem_Icc.mp hx').1 (Finset.mem_Icc.mp hx').2 y))
          (Finset.sum_nonneg fun z _ => ?_)
      split
      · exact ht (Finset.mem_Icc.mp hy).1 (Finset.mem_Icc.mp hy).2 z
      · exact le_rfl
  refine ⟨d,hd,?_,?_⟩
  · have hm : d ∈ segSums g := by
      apply of_not_not
      intro hnot
      rw [List.count_eq_zero_of_not_mem hnot,Nat.cast_zero] at hx
      linarith
    obtain ⟨l,s,t,rfl,_,rfl⟩ := mem_segSums_iff.mp hm
    rw [← hperm.sum_eq,List.sum_append,List.sum_append]
    omega
  · rcases lt_or_ge d (2*(n+2)) with hlt|hle
    · have hb : ∀ x ∈ g, x < n+2 := fun x hx' =>
        Nat.lt_succ_of_le (mem_inventoryList_le _ (hperm.mem_iff.mp hx')).2
      have hh : ((segSums g).count d:ℝ) ≤ (fullWindows d g:ℝ)+1 := by
        exact_mod_cast count_full_windows hd hlt g ha hb
      exact Or.inl ⟨hlt,by linarith⟩
    · have hh : 2*((1+e)*W) + e*W ≤ (f d:ℝ) := hlong d hle
      exact Or.inr ⟨hle,by linarith⟩

end
end Superlinear
#print axioms Superlinear.failure_witness
