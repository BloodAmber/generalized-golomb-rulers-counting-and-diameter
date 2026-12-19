import Counting.LowerBounds.LayerFirstFailure

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}
variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w
open Shannon Real RulerScaling WordMass
variable {i : ℕ} {W : ℕ → List ℕ → ℝ} {t : ℝ}

open ExactRuler Marks

lemma cost {c : ℝ}
    (hg : ∀ i ∈ g, i ∈ J) (hv : ∀ i ∈ J, (g.count i:ℝ) ≤ c*M i) :
    (g.sum:ℝ) ≤ c*∑ i ∈ J, M i * i := by
  have ht := by_count g hg (fun i => (i:ℝ))
  rw [Nat.cast_list_sum,ht,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv i hi) (Nat.cast_nonneg _)

lemma Profile.degree_le (h : Profile k s L B w) (y : ℕ) : M y ≤ y := by
  unfold degree edgeMix
  rw [sum_comm,← one_mul (y:ℝ),← h.total,sum_mul]
  refine sum_le_sum fun b hb => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg b hb)
  unfold block
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hs : (J).filter (fun x => y ≤ b ∧ x ≤ b ∧ b < y+x) ⊆ Ioc (b-y) b := by
    intro i hi
    simp only [mem_filter,mem_Ioc] at *
    omega
  apply Nat.cast_le.mpr
  exact (card_le_card hs).trans (by rw [Nat.card_Ioc]; omega)

lemma Profile.ruler (h : Profile k s L B w) {c : ℝ} (hc : 0 ≤ c) (hu : c < 1)
    {n : ℕ} (hs : c*(∑ i ∈ J, M i * i) < n)
    (hg : ∀ i ∈ g, i ∈ J) (hv : ∀ i ∈ J, (g.count i:ℝ) ≤ c*M i)
    (ha : AdjOk (k+1) g)
    (hd : ¬ ∃ a ∈ Ioc k n, a ≤ (segSums g).count a)
    : marks g ∈ sets n lmCap := by
  classical
  have hp (i) (hi : i ∈ g) := h.low.trans (mem_Icc.mp (hg i hi)).1
  have hh : g.sum < n := by exact_mod_cast (cost hg hv).trans_lt hs
  rw [sets,mem_filter,mem_powerset]
  refine ⟨?_,?_⟩
  · intro x hx
    have := LMTransfer.build_le 0 g x (List.mem_toFinset.mp hx)
    exact mem_range.mpr (by omega)
  intro a
  rw [sorted_marks hp,distances]
  by_cases hm : a ∈ segSums g
  · by_cases hk : a ≤ k
    · have hpos := segSums_pos hp a hm
      rw [count_segSums_eq_count_add_multiSegSums,
        (adjSumGe_iff_count_multiSegSums_zero hp).mp ((bridge _ _).mp ha) a hpos hk,
        add_zero]
      by_cases hh : a ∈ g
      · have ht := (hv a (hg a hh)).trans (mul_le_mul_of_nonneg_left (h.degree_le a) hc)
        have ha' := ht.trans_lt (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hpos) hu)
        have := Nat.cast_lt (α:=ℝ) |>.mp ha'
        unfold lmCap
        omega
      · simp [List.count_eq_zero_of_not_mem hh]
    · have hle : a ≤ n := by
        obtain ⟨l,s,t,rfl,_,rfl⟩ := mem_segSums_iff.mp hm
        simp only [List.sum_append] at hh
        omega
      have : ¬ a ≤ (segSums g).count a := fun he =>
        hd ⟨a,mem_Ioc.mpr ⟨by omega,hle⟩,he⟩
      unfold lmCap
      omega
  · simp [List.count_eq_zero_of_not_mem hm]

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.ruler
