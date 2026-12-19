import Counting.LowerBounds.BlendDistance
import Counting.LowerBounds.BlendVisitTail

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}
local notation "D" => letters k r
local notation "P" => prob k r
local notation "d" => mass k r
local notation "M" => walk k r i

open Greedy Adjacency Classical

lemma mass_support (h : Size k r) (hi : i ∈ D) (g : List ℕ) (hg : ∀ x ∈ g, x ∈ D) :
    0 ≤ M g ∧ (M g ≠ 0 → AdjOk (k+1) g) := by
  induction g generalizing i with
  | nil => simp [walk,AdjOk]
  | cons x xs ih =>
    have hx := hg x (by simp)
    obtain ⟨hn,ha⟩ := ih hx (fun y hy => hg y (by simp [hy]))
    rw [walk]
    refine ⟨mul_nonneg (nn h hi x) hn,fun he => ?_⟩
    cases xs with
    | nil => trivial
    | cons y ys =>
      have ht := right_ne_zero_of_mul he
      refine ⟨?_,ha ht⟩
      exact supported (k:=k) (r:=r) (i:=x) (j:=y) (by
        intro hh
        exact ht (by simp [walk,prob,hh]))

theorem path_law (h : Size k r) (hi : i ∈ D) (n : ℕ) :
    ∃ S : Finset (List ℕ), (∀ g ∈ S, ∀ x ∈ g, x ∈ D) ∧
      (∀ g ∈ S, g.length = n) ∧ (∑ g ∈ S, M g) = 1 := by
  induction n with
  | zero => exact ⟨{[]},by simp [walk]⟩
  | succ n ih =>
    obtain ⟨S,hs,hn,hm⟩ := ih
    let a := fun p : List ℕ × ℕ => p.1 ++ [p.2]
    refine ⟨(S ×ˢ D).image a,?_,?_,?_⟩
    · intro g hg
      obtain ⟨⟨p,x⟩,hp,rfl⟩ := mem_image.mp hg
      obtain ⟨hp,hx⟩ := mem_product.mp hp
      intro i hi
      simp only [a,List.mem_append,List.mem_singleton] at hi
      rcases hi with h|rfl
      · exact hs p hp i h
      · exact hx
    · intro g hg
      obtain ⟨⟨p,x⟩,hp,rfl⟩ := mem_image.mp hg
      simp [a,hn p (mem_product.mp hp).1]
    · have inj : Function.Injective a := by
        rintro ⟨p,x⟩ ⟨q,y⟩ h
        have he := congrArg List.reverse h
        simp [a] at he
        exact Prod.ext he.2 he.1
      rw [sum_image inj.injOn,sum_product,← hm]
      refine sum_congr rfl fun g hg => ?_
      simp only [a,append,← mul_sum,stochastic h (last_mem hi (hs g hg)),mul_one]

lemma list_mass (S : Finset (List ℕ)) :
    (S.toList.map M).sum = ∑ g ∈ S, M g := by
  rw [← List.sum_toFinset _ S.nodup_toList]
  simp

theorem good_mass (h0 : Size k r) (hi : i ∈ D)
    {η c : ℝ} (he : 0 < η) (hc : 0 < c) (hlow : 1 ≤ η*r)
    (hz : 2*η*(4*(k:ℝ)^2) < ∑ j ∈ D, (d j:ℝ))
    (n : ℕ) (hbudget : ((n:ℕ):ℝ) + (2*c+4)*η*(4*(k:ℝ)^2) ≤ c*(∑ j ∈ D, (d j:ℝ)))
    (R : Finset ℕ) (hr : ∀ a ∈ R, k < a) :
    ∃ G : Finset (List ℕ), (∀ g ∈ G, ∀ i ∈ g, i ∈ D) ∧
      (∀ g ∈ G, g.length = n) ∧ (∀ g ∈ G, AdjOk (k+1) g) ∧
      (∀ g ∈ G, Within k r c g) ∧
      (∀ g ∈ G, ∀ a ∈ R, ((segSums g).count a:ℝ) ≤ (1+η)*c*a+1) ∧
      1 - (D).card * exp (-(log (1+η)*η*r)) -
        R.card * exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) ≤ ∑ g ∈ G, M g := by
  obtain ⟨S,hs,hn,hm⟩ := path_law h0 hi n
  let U := S.filter (fun g => Within k r c g)
  let V := S.filter (fun g => ¬ Within k r c g)
  have hV : ∑ g ∈ V, M g ≤ (D).card * exp (-(log (1+η)*η*r)) := by
    have hv (g) (hg : g ∈ V.toList) := mem_filter.mp (mem_toList.mp hg : g ∈ V)
    rw [← list_mass]
    apply visit_tail h0 hi he.le hlow hz (n) hbudget _ V.nodup_toList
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
    (mass_support h0 hi g (hs g (hw' g hg).1)).2 (hw g hg).2
  let ok := fun (a : ℕ) (g : List ℕ) => ((segSums g).count a:ℝ) ≤ (1+η)*c*a+1
  let A := fun a => W.filter (fun g => ¬ ok a g)
  have hA (a) (ha : a ∈ R) :
      ∑ g ∈ A a, M g ≤ exp (-(((1+η)*log (1+η)-η)*(c*k)/2)) := by
    have h (g) (hg : g ∈ (A a).toList) := mem_filter.mp (mem_toList.mp hg : g ∈ A a)
    rw [← list_mass]
    exact distance_tail h0 hi (hr a ha) hc he _ (A a).nodup_toList
      (fun g hg => hs g (hw' g (h g hg).1).1)
      n (fun g hg => hn g (hw' g (h g hg).1).1)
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
    have hnn := (mass_support h0 hi g (hs g (hw' g hg).1)).1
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

end RulerInterval.Blend
#print axioms RulerInterval.Blend.good_mass
