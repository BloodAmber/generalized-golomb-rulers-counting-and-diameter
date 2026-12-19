import Counting.Relative.Transfer
import Counting.Exact.ShortOrbit

noncomputable section
namespace RulerInterval.Relative
open Greedy Marks Finset Real LMTransfer

lemma recover_half {g : List ℕ} {m : ℕ} (hl : g.length = m) (hr : g.reverse = g) :
    g = g.take ((m+1)/2) ++ (g.take (m/2)).reverse := by
  have he := congrArg (List.take (m/2)) hr
  rw [List.take_reverse,hl,show m-m/2 = (m+1)/2 by omega] at he
  rw [← he,List.reverse_reverse,List.take_append_drop]

def half (m : ℕ) (g : List ℕ) := build 0 (g.take ((m+1)/2))

lemma fixed_bound {K : ℝ} (hk : 1 ≤ K) (m S : ℕ) :
    (fixed m S : ℝ) ≤ exp ((S+1:ℝ)/K + ((m:ℝ)/2+2)*(1+log K)) := by
  let B := (LMTransfer.layer m S).filter fun g => g.reverse = g
  have he : fixed m S = B.card := by simp [fixed,B,Finset.sum_boole]
  have hp {g : List ℕ} (hg : g ∈ B) : ∀ x ∈ g.take ((m+1)/2), 0 < x :=
    fun x hx => (mem_layer.mp (mem_filter.mp hg).1).1.1 x (List.mem_of_mem_take hx)
  have hi : Set.InjOn (half m) B := by
    intro g hg l hl h
    have e := Marks.unique _ _ (((sorted_build 0 (hp hg)).symm.trans
      (congrArg sorted h)).trans (sorted_build 0 (hp hl)))
    have e' := congrArg (List.take (m/2)) e
    simp only [List.take_take,min_eq_left (show m/2 ≤ (m+1)/2 by omega)] at e'
    exact (recover_half (mem_layer.mp (mem_filter.mp hg).1).1.2.1 (mem_filter.mp hg).2).trans
      (by rw [e,e']; exact (recover_half (mem_layer.mp (mem_filter.mp hl).1).1.2.1
        (mem_filter.mp hl).2).symm)
  let M := (m:ℝ)/2+2
  have hs : B.image (half m) ⊆ (range (S+1)).powerset := by
    intro A ha
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    apply mem_powerset.mpr
    intro x hx
    have hb := build_le 0 (g.take ((m+1)/2)) x (List.mem_toFinset.mp hx)
    have hsum := (mem_layer.mp (mem_filter.mp hg).1).2
    rw [← List.take_append_drop ((m+1)/2) g,List.sum_append] at hsum
    exact mem_range.mpr (by omega)
  have hb : ((B.image (half m)).card:ℝ)*exp (-M*(1+log K)) ≤ exp ((S+1:ℝ)/K) := by
    rw [← nsmul_eq_mul,← sum_const,← Nat.cast_succ]
    apply le_trans _ (weight_sum (d:=1) one_pos (by linarith) (S+1))
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => (exp_pos _).le))
    intro A ha
    have hc : (A.card:ℝ) ≤ M := by
      obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
      have he : (half m g).card = (g.take ((m+1)/2)).length+1 := by
        rw [← length_points 0,← sorted_build 0 (hp hg),sorted,length_sort]
        rfl
      have h : 2*(half m g).card ≤ m+4 := by rw [he,List.length_take]; omega
      have : 2*((half m g).card:ℝ) ≤ m+4 := by exact_mod_cast h
      unfold M
      linarith
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right (show -M ≤ (RulerGrid.pairs A 1:ℝ)-A.card by
      linarith [Nat.cast_nonneg (α:=ℝ) (RulerGrid.pairs A 1)]) (log_nonneg hk)
    linarith [charge_le (S+1) 1 A]
  rw [he,← card_image_of_injOn hi]
  rw [show (S+1:ℝ)/K+M*(1+log K) = (S+1:ℝ)/K- -M*(1+log K) by ring,
    exp_sub,le_div_iff₀ (exp_pos _)]
  exact hb

end RulerInterval.Relative
#print axioms RulerInterval.Relative.fixed_bound
