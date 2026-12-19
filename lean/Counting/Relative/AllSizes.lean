import Counting.Relative.MirrorHalf

noncomputable section
namespace RulerInterval.Relative
open Greedy LMScale Finset Real LMTransfer

def classesAt (r S : ℕ) := (LMTransfer.layer r S).image unoriented

def allSizes (m S : ℕ) := ∑ r ∈ range (m+1), (classesAt r S).card
def sumShort (H m S : ℕ) := ∑ r ∈ range (m+1), short H r S

theorem covers {K t r : ℕ} {g : List ℕ}
    (hg : g ∈ LMTransfer.layer r (greedySum lmCap (K+1) t)) :
    r ≤ K*(K+1)/2+t := by
  obtain ⟨⟨hp,hl,hs⟩,he⟩ := mem_layer.mp hg
  by_contra! h
  let u := r-K*(K+1)/2
  have hu : t < u := by unfold u; omega
  have hb := greedy_lower_bound_of_segSums lmCap (K+1) u g hp hs
    (by rw [cap_lmCap_eq]; omega)
  rw [he,greedySum,greedySum] at hb
  have := Nat.mul_lt_mul_of_pos_right hu (show 0 < K+1+1 by omega)
  omega

theorem exact_all (m S : ℕ) :
    2*allSizes m S = ∑ r ∈ range (m+1), (N r S + fixed r S) := by
  simp only [allSizes,classesAt,mul_sum,orbit_size]

lemma sandwich_all {K : ℝ} {S m H : ℕ} (hk : 1 ≤ K)
    (hm : (m:ℝ)+1 ≤ (K^2/2+4*K)) :
    let a := (2:ℝ)*allSizes m S
    let b := (sumShort H m S:ℝ)
    let e := ((rejected (S+1) H ((K^2/2+4*K))).card:ℝ)
    let f := exp ((S+1:ℝ)/K + ((m:ℝ)/2+2)*(1+log K))
    (N m S:ℝ) ≤ a ∧ b ≤ a+(m+1:ℝ)*e ∧ a ≤ b+(m+1:ℝ)*f := by
  intro a b e f
  have ha : a = ∑ r ∈ range (m+1), ((N r S:ℝ) + fixed r S) := by
    unfold a
    exact_mod_cast exact_all m S
  have hb : b = ∑ r ∈ range (m+1), (short H r S:ℝ) := by simp [b,sumShort]
  rw [ha,hb]
  refine ⟨?_,?_,?_⟩
  · have h := single_le_sum (f:=fun r => ((N r S:ℝ) + fixed r S))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_self m))
    exact le_trans (by simp) h
  · rw [show (m+1:ℝ)*e = ∑ _r ∈ range (m+1), e by simp,← sum_add_distrib]
    apply sum_le_sum
    intro r hr
    have h : (r:ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))
    have ht := (span_sandwich (m:=r) (S:=S) (D:=H) (M:=(K^2/2+4*K)) (by linarith)).2
    rw [span_transfer] at ht
    have h' : (short H r S:ℝ) ≤ N r S + e := by unfold e; exact_mod_cast ht
    linarith [Nat.cast_nonneg (α:=ℝ) (fixed r S)]
  · rw [show (m+1:ℝ)*f = ∑ _r ∈ range (m+1), f by simp,← sum_add_distrib]
    apply sum_le_sum
    intro r hr
    have h : (r:ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hr))
    have ht := (span_sandwich (m:=r) (S:=S) (D:=H) (M:=(K^2/2+4*K)) (by linarith)).1
    rw [span_transfer] at ht
    apply add_le_add (Nat.cast_le.mpr ht)
    exact (fixed_bound hk r S).trans (exp_le_exp.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith [log_nonneg hk]))))

end RulerInterval.Relative
#print axioms RulerInterval.Relative.covers
#print axioms RulerInterval.Relative.exact_all
#print axioms RulerInterval.Relative.sandwich_all
