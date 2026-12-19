import Counting.Relative.LengthTail
import Counting.Interval.IntervalFamily

noncomputable section
namespace RulerInterval.LengthTilt
open Greedy Finset Real Relative Filter
open scoped Classical
variable {K n : ℕ} {A : Finset ℕ}

def hist (A : Finset ℕ) (d : ℕ) := (code A).2.count d

lemma valid (ha : A ∈ sets n lmCap) :
    (∀ d, hist A d ≤ lmCap d) ∧ (∀ i ∈ (code A).2, 0 < i) ∧ (code A).2.sum ≤ n := by
  rcases A.eq_empty_or_nonempty with rfl|he
  · simp [hist,code]
  obtain ⟨_,_,hs,hv⟩ := word_valid ha he
  refine ⟨fun d => ?_,(code_spec he).1,by simpa [revWord] using hs⟩
  specialize hv d
  rw [Saturation.count_segSums_eq_count_add_multiSegSums,revWord,List.count_reverse] at hv
  exact (Nat.le_add_right _ _).trans hv

lemma weighted (ha : A ∈ sets n lmCap) :
    ∑ i ∈ Icc 1 K, ((lmCap i:ℝ)-hist A i)*((K:ℝ)-i) ≤
      capacity K n - (K:ℝ)*gaps A := by
  let g := (code A).2
  have hlen : g.length = gaps A := by simpa [revWord,g] using word_length A
  obtain ⟨_,hg,hn⟩ := valid ha
  change ∀ i ∈ g, 0 < i at hg
  change g.sum ≤ n at hn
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
    clear hlen hg hn
    generalize g = l at hp ⊢
    induction l with
    | nil => simp
    | cons i g ih =>
      simp only [List.length_cons,List.sum_cons,List.map_cons,Nat.cast_add,Nat.cast_one]
      linarith [hp i (by simp),ih (fun j hj => hp j (by simp [hj]))]
  rw [hlen,sum_prices (K:=K) (w:=w) (fun i hi => if_neg hi)] at hb

  have hg' : (K:ℝ)*gaps A ≤ n + ∑ i ∈ Icc 1 K, (hist A i:ℝ)*((K:ℝ)-i) := by
    apply hb.trans
    refine add_le_add (Nat.cast_le.mpr hn) (sum_le_sum fun i hi => ?_)
    simp only [w,if_pos hi,hist,g,le_refl]
  simp only [sub_mul,sum_sub_distrib,capacity]
  linarith

def unused (K : ℕ) (A : Finset ℕ) :=
  ∑ i ∈ Icc 1 K, ((lmCap i:ℝ)-hist A i)

lemma unused_le (hk : 30 ≤ K) (hl : 12000000 ≤ log K) (ha : A ∈ sets n lmCap)
    (hs : log K/K/4*(capacity K n - (K:ℝ)*gaps A) ≤ 128*loss K) :
    unused K A ≤ 49*loss K := by
  have h := strip_bound hk hl (hist A) (valid ha).1
  have hp : 0 ≤ log K/K/2 := by
    have : 0 ≤ log K := by linarith
    positivity
  unfold rate at h
  unfold unused
  linarith [mul_le_mul_of_nonneg_left (weighted (K:=K) ha) hp]

end RulerInterval.LengthTilt
#print axioms RulerInterval.LengthTilt.unused_le
