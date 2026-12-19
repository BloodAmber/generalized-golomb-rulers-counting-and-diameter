import Counting.LowerBounds.LayerCandidates
import Mathlib.Data.List.Infix

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}

open scoped Classical

def tally (f : List ℕ → ℝ) (g : List ℕ) := (g.inits.map f).sum

lemma tally_snoc (f : List ℕ → ℝ) (g : List ℕ) (y : ℕ) :
    tally f (g++[y]) = tally f g + f (g++[y]) := by
  simp [tally,List.inits_append]

def flags (k s : ℕ) (g : List ℕ) : ℝ := if near k s g then 1 else 0
def loadBand (k s : ℕ) (g : List ℕ) : ℝ :=
  ∑ d ∈ Ioc k (k+6*s), ((segSums g).count d : ℝ)

lemma load_snoc (g : List ℕ) (y k s : ℕ) :
    loadBand k s g + flags k s (g++[y]) ≤ loadBand k s (g++[y]) := by
  unfold loadBand
  simp_rw [List.Perm.count_eq (segSums_append_singleton_perm g y),List.count_append,
    Nat.cast_add]
  rw [sum_add_distrib]
  apply add_le_add_left
  unfold flags
  split
  · next h =>
      obtain ⟨d,hd,hm⟩ := h
      have hp := (mem_Ioc.mp hd).1
      have hmem : d ∈ suffixSumsPlus y g := by
        simpa using ((suffix_split g 0 y d).mp hm).resolve_left (by omega)
      apply le_trans _ (single_le_sum (f:=fun a => ((suffixSumsPlus y g).count a:ℝ))
        (fun i _ => Nat.cast_nonneg _) hd)
      dsimp only
      exact_mod_cast (show 1 ≤ (suffixSumsPlus y g).count d from List.count_pos_iff.mpr hmem)
  exact sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem exceptions (k s : ℕ) (g : List ℕ) :
    tally (flags k s) g ≤ loadBand k s g := by
  induction g using List.reverseRecOn with
  | nil =>
    have hn : ¬ near k s [] := by
      simp only [near,mem_Ioc,suffixSumsPlus,List.mem_singleton]
      rintro ⟨d,hd,rfl⟩
      omega
    simp [flags,hn,tally,loadBand,segSums]
  | append_singleton g y ih =>
    rw [tally_snoc]
    exact (add_le_add_right ih _).trans (load_snoc g y k s)

lemma load_bound {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ d ∈ Ioc k (k+6*s), ((segSums g).count d:ℝ) ≤ c*d) :
    loadBand k s g ≤ 6*(s:ℝ)*(c*(k+6*(s:ℝ))) := by
  unfold loadBand
  apply le_trans (sum_le_sum (s:=Ioc k (k+6*s)) (fun d hd =>
    (hb d hd).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ioc.mp hd).2) hc)))
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.add_sub_cancel_left]
  push_cast
  exact le_rfl

end RulerInterval.Layers
#print axioms RulerInterval.Layers.exceptions
