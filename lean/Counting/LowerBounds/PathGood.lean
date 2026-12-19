import Counting.LowerBounds.PathLaw
namespace RulerInterval
open Finset RulerScaling WordMass Real
noncomputable section
variable {K L : ℕ}
local notation "D" => Icc L K
local notation "P" => transitionKernel (K+1) (stockR K L)
local notation "M" => stationaryMass K (inventory K L)
local notation "d" => degree K L

open Adjacency Greedy Classical

lemma list_mass (S : Finset (List ℕ)) :
    (S.toList.map M).sum = ∑ g ∈ S, M g := by
  rw [← List.sum_toFinset _ S.nodup_toList]
  simp

theorem good_mass (hl : 1 ≤ L) (hu : 2*L ≤ K+1)
    {η c : ℝ} (he : 0 < η) (hc : 0 < c) (hlow : 1 ≤ η*L)
    (hz : 2*η*(K:ℝ)^2 < ∑ j ∈ D, (d j:ℝ))
    (n : ℕ) (hbudget : ((n+1:ℕ):ℝ) + (2*c+4)*η*(K:ℝ)^2 ≤ c*(∑ j ∈ D, (d j:ℝ)))
    (R : Finset ℕ) (hr : ∀ a ∈ R, K < a) :
    ∃ G : Finset (List ℕ), (∀ g ∈ G, ∀ i ∈ g, i ∈ D) ∧
      (∀ g ∈ G, g.length = n+1) ∧ (∀ g ∈ G, AdjOk (K+1) g) ∧
      (∀ g ∈ G, Within K L c g) ∧
      (∀ g ∈ G, ∀ a ∈ R, ((segSums g).count a:ℝ) ≤ (1+η)*c*a+1) ∧
      1 - (D).card * exp (-(log (1+η)*η*L)) -
        R.card * exp (-(((1+η)*log (1+η)-η)*(c*K)/2)) ≤ ∑ g ∈ G, M g := by
  have hlu : L ≤ K := by omega
  obtain ⟨S,hs,hn,hm⟩ := path_law hl hlu n
  let U := S.filter (fun g => Within K L c g)
  let V := S.filter (fun g => ¬ Within K L c g)
  have hV : ∑ g ∈ V, M g ≤ (D).card * exp (-(log (1+η)*η*L)) := by
    have hv (g) (hg : g ∈ V.toList) := mem_filter.mp (mem_toList.mp hg : g ∈ V)
    rw [← list_mass]
    apply visit_tail hl hu he.le hlow hz (n+1) hbudget _ V.nodup_toList
      (fun g hg => hs g (hv g hg).1) (fun g hg => hn g (hv g hg).1)
    intro g hg
    have hb := (hv g hg).2
    unfold Within at hb
    push_neg at hb
    exact hb
  have hU : (∑ g ∈ U, M g) + (∑ g ∈ V, M g) = 1 :=
    (sum_filter_add_sum_filter_not S _ M).trans hm
  let W := U.filter (fun g => M g ≠ 0)
  have hw (g) (hg : g ∈ W) := mem_filter.mp hg
  have hw' (g) (hg : g ∈ W) := mem_filter.mp (show g ∈ U from (hw g hg).1)
  have hW : ∑ g ∈ W, M g = ∑ g ∈ U, M g := by
    apply sum_subset (filter_subset _ _)
    intro g hg h
    by_contra he'
    exact h (mem_filter.mpr ⟨hg,he'⟩)
  have adj (g) (hg : g ∈ W) :=
    (mass_support hl hlu g (hs g (hw' g hg).1)).2 (hw g hg).2
  let ok := fun (a : ℕ) (g : List ℕ) => ((segSums g).count a:ℝ) ≤ (1+η)*c*a+1
  let A := fun a => W.filter (fun g => ¬ ok a g)
  have hA (a) (ha : a ∈ R) :
      ∑ g ∈ A a, M g ≤ exp (-(((1+η)*log (1+η)-η)*(c*K)/2)) := by
    have h (g) (hg : g ∈ (A a).toList) := mem_filter.mp (mem_toList.mp hg : g ∈ A a)
    rw [← list_mass]
    exact distance_tail hl hlu hc he (hr a ha) (n+1) _ (A a).nodup_toList
      (fun g hg => hs g (hw' g (h g hg).1).1)
      (fun g hg => hn g (hw' g (h g hg).1).1)
      (fun g hg => adj g (h g hg).1)
      (fun g hg => (hw' g (h g hg).1).2)
      (fun g hg => lt_of_not_ge (h g hg).2)
  let G := W.filter (fun g => ∀ a ∈ R, ok a g)
  have hg' (g) (hg : g ∈ G) := (mem_filter.mp hg).1
  refine ⟨G,fun g hg => hs g (hw' g (hg' g hg)).1,
    fun g hg => hn g (hw' g (hg' g hg)).1,fun g hg => adj g (hg' g hg),
    fun g hg => (hw' g (hg' g hg)).2,fun g hg => (mem_filter.mp hg).2,?_⟩
  have hb : ∑ g ∈ W, M g ≤ (∑ g ∈ G, M g) + ∑ a ∈ R, ∑ g ∈ A a, M g := by
    simp only [G,A,sum_filter]
    rw [sum_comm (s:=R),← sum_add_distrib]
    apply sum_le_sum
    intro g hg
    have hnn := (mass_support hl hlu g (hs g (hw' g hg).1)).1
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split <;> simp [hnn])
    · rename_i h
      push_neg at h
      obtain ⟨a,ha,h⟩ := h
      rw [zero_add]
      apply le_trans _ (single_le_sum (fun i _ => by split <;> simp [hnn]) ha)
      simp [h]
  have ht := sum_le_sum hA
  rw [sum_const,nsmul_eq_mul] at ht
  linarith

end
end RulerInterval
#print axioms RulerInterval.list_mass
#print axioms RulerInterval.good_mass
