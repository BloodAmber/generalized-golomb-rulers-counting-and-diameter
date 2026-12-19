import Counting.Interval.IntervalShort
namespace RulerInterval
open Finset Greedy Marks Saturation Real Filter
noncomputable section

lemma gap_word {n : ℕ} {f : ℕ → ℕ} {A : Finset ℕ} (ha : A ∈ sets n f) :
    ∃ g : List ℕ, g.length = gaps A ∧ (∀ i ∈ g, 0 < i) ∧ g.sum ≤ n ∧
      ∀ i, (segSums g).count i ≤ f i := by
  classical
  have h := mem_filter.mp (show A ∈ (range n).powerset.filter
    (fun B => ∀ d, (differences (sorted B)).count d ≤ f d) from ha)
  have hs : (sorted A).Pairwise (· < ·) := Finset.sort_sorted_lt A
  have hc : (sorted A).length = A.card := Finset.length_sort _
  cases he : sorted A with
  | nil =>
    rw [he] at hc
    exact ⟨[],by simp [gaps,← hc],by simp,by simp,by simp [segSums]⟩
  | cons a l =>
    rw [he] at hs
    obtain ⟨g,hg,hp⟩ := recover a l hs
    have hh := hp.trans he.symm
    have hm : a+g.sum ∈ sorted A := by
      rw [← hh]
      exact List.mem_of_getLast? (last_point a g)
    have hn := mem_range.mp (mem_powerset.mp h.1 ((mem_sort (r := (· ≤ ·))).mp hm))
    rw [← hh,length_points] at hc
    exact ⟨g,by simp [gaps,← hc],hg,by omega,fun i => by rw [← distances a g,hh]; exact h.2 i⟩

lemma gap_cost {K n : ℕ} {f : ℕ → ℕ} {A : Finset ℕ} (ha : A ∈ sets n f) :
    (K:ℝ)*gaps A ≤ n + ∑ i ∈ Icc 1 K, (f i:ℝ)*(K-i:ℝ) := by
  obtain ⟨g,hlen,hg,hn,hf⟩ := gap_word ha
  let w := fun i : ℕ => if i ∈ Icc 1 K then (K:ℝ)-i else 0
  have hp (i) (hi : i ∈ g) : (K:ℝ) ≤ (i:ℝ)+w i := by
    unfold w
    split
    · linarith
    · rename_i h
      have := hg i hi
      simp only [mem_Icc] at h
      rw [add_zero]
      exact_mod_cast (show K ≤ i by omega)
  have hb : (K:ℝ)*g.length ≤ (g.sum:ℝ)+(g.map w).sum := by
    clear hlen hg hn hf
    induction g with
    | nil => simp
    | cons i g ih =>
      simp only [List.length_cons,List.sum_cons,List.map_cons,Nat.cast_add,Nat.cast_one]
      linarith [hp i (by simp),ih (fun j hj => hp j (by simp [hj]))]
  rw [hlen,sum_prices (K:=K) (w:=w) (fun i hi => if_neg hi)] at hb
  apply hb.trans
  apply add_le_add (Nat.cast_le.mpr hn)
  apply sum_le_sum
  intro i hi
  dsimp [w]
  rw [if_pos hi]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (Nat.cast_le.mpr (mem_Icc.mp hi).2))
  have h := hf i
  rw [count_segSums_eq_count_add_multiSegSums] at h
  exact Nat.cast_le.mpr (by omega)

lemma gap_ceiling {K n : ℕ} {c E : ℝ} {f : ℕ → ℕ} (hc : 0 < c) (he : 0 ≤ E)
    (hk : 1 ≤ (K:ℝ)) (hn : (n:ℝ) ≤ c*((K:ℝ)+1)^3/3)
    (hf : ∀ i ∈ Icc 1 K, (f i:ℝ) ≤ c*i+E)
    {A : Finset ℕ} (ha : A ∈ sets n f) :
    (gaps A:ℝ) ≤ c*(K:ℝ)^2/2+(3*c+E)*K := by
  have h := gap_cost (K:=K) ha
  have ht : ∑ i ∈ Icc 1 K, (f i:ℝ)*(K-i:ℝ) ≤
      ∑ i ∈ Icc 1 K, (c*((K:ℝ)*i-(i:ℝ)^2)+E*K) := by
    refine sum_le_sum fun i hi => ?_
    have hi' : (i:ℝ) ≤ K := Nat.cast_le.mpr (mem_Icc.mp hi).2
    linarith [mul_le_mul_of_nonneg_right (hf i hi) (sub_nonneg.mpr hi'),
      mul_nonneg he (Nat.cast_nonneg (α:=ℝ) i)]
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,linear_sum,square_sum,
    sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (K:ℝ) by linarith)
  linarith [mul_le_mul_of_nonneg_left hk hc.le,
    mul_le_mul_of_nonneg_left hk (show 0 ≤ c*K by positivity),hc]

theorem gap_upper {c a : ℝ} {f : ℕ → ℕ}
    (hc : 0 < c) (hu : LinearUpper f c) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ A ∈ sets n f, (gaps A:ℝ) ≤ (c/2+a)*(layer c n:ℝ)^2 := by
  obtain ⟨B,α,hb,hα,_,hf⟩ := envelope hc hu
  filter_upwards [(layer_limit hc).eventually (error_small (c:=c) (A:=B) hα ha),
    (layer_limit hc).eventually (eventually_ge_atTop 1)] with n herr hk
  intro A hA
  have h1 : 1 ≤ (layer c n:ℝ) := by exact_mod_cast hk
  apply (gap_ceiling hc (by positivity) h1 (layer_bracket hc n).2 (hf _) hA).trans
  have hh := le_mul_of_one_le_right
    (show 0 ≤ (4*c+10+B*(layer c n:ℝ)^(1-α))*layer c n by positivity)
    (show 1 ≤ log (layer c n)+1 by linarith [log_nonneg h1])
  linarith [mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) (layer c n))]

end
end RulerInterval
#print axioms RulerInterval.gap_cost
#print axioms RulerInterval.gap_upper
