import Diameter.Sublinear.SublinearPowerSum
import Foundations.ExactRuler

noncomputable section
namespace Sublinear
open Finset Real ExactRuler Greedy Filter Topology

lemma gap_price (K : ℕ) (g : List ℕ) (hg : ∀ i ∈ g, 0 < i) :
    (K:ℝ)*g.length ≤ g.sum + ∑ i ∈ Icc 1 K, ((K:ℝ)-i)*g.count i := by
  induction g with
  | nil => simp
  | cons a g ih =>
    have ha := hg a (by simp)
    have h := ih (fun i hi => hg i (by simp [hi]))
    have he (i : ℕ) : ((K:ℝ)-i)*(List.count i (a::g):ℝ) =
        ((K:ℝ)-i)*g.count i + (if a = i then (K:ℝ)-i else 0) := by
      by_cases hi : a = i <;> simp [List.count_cons,hi]
      ring
    simp only [List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,he,sum_add_distrib,
      sum_ite_eq,mem_Icc]
    split <;> rename_i hx
    · linarith
    · have hh : (K:ℝ) ≤ a := by exact_mod_cast (show K ≤ a by omega)
      linarith

lemma power_price {p : ℝ} (hp : 0 < p) {K : ℕ} (hk : 0 < K) :
    ∑ i ∈ Icc 1 K, ((K:ℝ)-i)*(i:ℝ)^p ≤
      (K:ℝ)^(p+1+1)*(1/(p+1)-1/(p+1+1)) + (K:ℝ)^(p+1) := by
  have he (i : ℕ) (hi : i ∈ Icc 1 K) :
      ((K:ℝ)-i)*(i:ℝ)^p = K*(i:ℝ)^p - (i:ℝ)^(p+1) := by
    have hx := (mem_Icc.mp hi).1
    rw [rpow_add_one (by positivity : (i:ℝ) ≠ 0)]
    ring
  rw [sum_congr rfl he,sum_sub_distrib,← mul_sum]
  have h := sub_le_sub (mul_le_mul_of_nonneg_left (power_sum_bounds hp K).2
    (Nat.cast_nonneg K (α:=ℝ))) (power_sum_bounds (show 0 < p+1 by linarith) K).1
  refine h.trans (le_of_eq ?_)
  rw [rpow_add_one (by positivity : (K:ℝ) ≠ 0) (p+1),rpow_add_one (by positivity : (K:ℝ) ≠ 0) p]
  ring

theorem lower_price {p c b : ℝ} {f : ℕ → ℕ} (hp : 0 < p) (hc : 0 < c) (hb : c < b)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    ∃ E : ℝ, ∀ K : ℕ, 0 < K → ∀ m g, Valid f m g →
      (K:ℝ)*m - (K:ℝ)*E - b*((K:ℝ)^(p+1+1)*(1/(p+1)-1/(p+1+1)) +
        (K:ℝ)^(p+1)) ≤ (g.sum:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually (gt_mem_nhds hb))
  refine ⟨∑ i ∈ Icc 1 N, (f i:ℝ),fun K hk m g hg => ?_⟩
  have hb' := hc.trans hb
  have h := gap_price K g hg.1
  rw [hg.2.1] at h
  let e := fun i : ℕ => if i ≤ N then (f i:ℝ) else 0
  have err : ∑ i ∈ Icc 1 K, e i ≤ ∑ i ∈ Icc 1 N, (f i:ℝ) := by
    unfold e
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi; simp only [mem_filter,mem_Icc] at hi ⊢; omega
    · intros; positivity
  have hterm (i : ℕ) (hi : i ∈ Icc 1 K) :
      ((K:ℝ)-i)*g.count i ≤ K*e i + b*(((K:ℝ)-i)*(i:ℝ)^p) := by
    obtain ⟨hl,hr⟩ := mem_Icc.mp hi
    have hx := sub_nonneg.mpr (Nat.cast_le.mpr hr : (i:ℝ) ≤ K)
    have hcount : (g.count i:ℝ) ≤ f i :=
      Nat.cast_le.mpr ((count_le_count_segSums g i).trans (hg.2.2 i))
    unfold e
    split
    · exact (mul_le_mul (by linarith [Nat.cast_nonneg i (α:=ℝ)]) hcount
        (by positivity) (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · next hi =>
      have ht : (f i:ℝ)/(i:ℝ)^p < b := hN i (by omega)
      have hu := hcount.trans ((div_lt_iff₀ (by positivity)).mp ht).le
      linarith [mul_le_mul_of_nonneg_left hu hx]
  have ht := sum_le_sum hterm
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  linarith [mul_le_mul_of_nonneg_left err (Nat.cast_nonneg K (α:=ℝ)),
    mul_le_mul_of_nonneg_left (power_price hp hk) hb'.le]

end Sublinear
#print axioms Sublinear.lower_price
