import Counting.LowerBounds.PathEntropy
import Counting.Interval.IntervalSets
namespace RulerInterval
open Finset RulerScaling WordMass Real
noncomputable section
variable {K L : ℕ}
local notation "D" => Icc L K
local notation "P" => transitionKernel (K+1) (stockR K L)
local notation "M" => stationaryMass K (inventory K L)
local notation "d" => degree K L

open Greedy ExactRuler Adjacency Saturation Marks

private lemma point_bound (a : ℕ) (g : List ℕ) :
    ∀ x ∈ points a g, x ≤ a + g.sum := by
  induction g generalizing a with
  | nil => simp [points, prefixSums]
  | cons y g ih =>
    intro x hx
    rw [Marks.step, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp
    · have h := ih (a + y) x hx
      simp [List.sum_cons] at h ⊢
      omega

lemma diameter_cost (hl : 1 ≤ L) {c : ℝ} (hc : 0 ≤ c)
    {g : List ℕ} (hg : ∀ i ∈ g, i ∈ D) (hw : Within K L c g) :
    (g.sum:ℝ) ≤ c*((K:ℝ)*(K+1)*(2*K+1)/6) := by
  have h := cost_le hg hw (fun i => (i:ℝ)) (fun i _ => Nat.cast_nonneg i)
  rw [← square_sum]
  have hh : (g.map (fun i : ℕ => (i:ℝ))).sum = (g.sum:ℝ) := by simp
  rw [hh] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ hc
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (fun _ hi => alphabet hl hi)
    (fun i _ _ => sq_nonneg (i:ℝ)))
  refine sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (Nat.cast_nonneg _)

lemma path_set (hl : 1 ≤ L) {c η : ℝ} (hc : 0 < c) (he : 0 < η)
    {n : ℕ} (hs : c*((K:ℝ)*(K+1)*(2*K+1)/6) < n)
    {f : ℕ → ℕ} (hf : ∀ i, L ≤ i → (1+η)*c*i+1 ≤ (f i:ℝ))
    {g : List ℕ} (hg : ∀ i ∈ g, i ∈ D) (hw : Within K L c g)
    (ha : AdjOk (K+1) g)
    (hd : ∀ a ∈ Icc (K+1) n, ((segSums g).count a:ℝ) ≤ (1+η)*c*a+1)
    (hu : L ≤ K) : marks g ∈ sets n f := by
  classical
  have hp (i) (hi : i ∈ g) := hl.trans (mem_Icc.mp (hg i hi)).1
  have hh : g.sum < n := by exact_mod_cast (diameter_cost hl hc.le hg hw).trans_lt hs
  rw [sets,mem_filter,mem_powerset]
  refine ⟨?_,?_⟩
  · intro x hx
    have := point_bound 0 g x (List.mem_toFinset.mp hx)
    exact mem_range.mpr (by omega)
  intro a
  rw [sorted_marks hp,distances]
  by_cases hm : a ∈ segSums g
  · by_cases hk : a ≤ K
    · have hpos := segSums_pos hp a hm
      rw [count_segSums_eq_count_add_multiSegSums,
        (adjSumGe_iff_count_multiSegSums_zero hp).mp ((bridge _ _).mp ha) a hpos hk,
        add_zero]
      by_cases h : a ∈ g
      · have h1 := hw a (hg a h)
        have h2 := hf a (mem_Icc.mp (hg a h)).1
        have h3 : (d a:ℝ) ≤ a := Nat.cast_le.mpr (min_le_left _ _)
        apply Nat.cast_le (α:=ℝ) |>.mp
        linarith [mul_le_mul_of_nonneg_left h3 hc.le,
          mul_nonneg (mul_nonneg he.le hc.le) (Nat.cast_nonneg (α:=ℝ) a)]
      · simp [List.count_eq_zero_of_not_mem h]
    · have hle : a ≤ n := by
        obtain ⟨l,s,t,rfl,_,rfl⟩ := mem_segSums_iff.mp hm
        simp only [List.sum_append] at hh
        omega
      exact Nat.cast_le (α:=ℝ) |>.mp ((hd a (mem_Icc.mpr ⟨by omega,hle⟩)).trans
        (hf a (by omega)))
  · simp [List.count_eq_zero_of_not_mem hm]

end
end RulerInterval
#print axioms RulerInterval.path_set
