import Counting.Inventory.SuperTransfer
import Diameter.Superlinear.AppendLayer

noncomputable section
open Classical Greedy Saturation Adjacency ExactRuler RulerScaling
namespace Superlinear

def candidates (f : ℕ → ℕ) (n v : ℕ) :=
  validWords (n+2) (inventoryList (stock f n v) (n+1))

def Reserve (f : ℕ → ℕ) (n : ℕ) (g : List ℕ) : Prop :=
  ∀ d, n+2 ≤ d → (segSums g).count d + (n+2)*f 1 ≤ f d

def failure (f : ℕ → ℕ) (n : ℕ) (g : List ℕ) : Bool := decide (¬ Reserve f n g)

def failed (f : ℕ → ℕ) (n v : ℕ) := (candidates f n v).filter (failure f n)

lemma candidate_good {f : ℕ → ℕ} {n v : ℕ} (hv : v ≤ f (n+1))
    {g : List ℕ} (hg : g ∈ candidates f n v) (hr : Reserve f n g) :
    g ∈ good f n v := by
  rw [candidates,mem_validWords_iff _ (inventoryList_sorted _ _),stock_list,bridge] at hg
  have ha := adjSumGe_iff_forall_mem_multiSegSums.mp hg.2
  rw [mem_good]
  simp only [Valid,and_assoc]
  apply (greedy_minimizer_iff_reduction _ _ _ _).mpr
  refine ⟨hg.1,adjSumGe_iff_forall_mem_multiSegSums.mpr (fun d hd => ?_),?_,?_⟩
  · exact le_trans (by omega : n+1 ≤ n+2) (ha _ hd)
  · rw [List.count_eq_zero_of_not_mem (show n+1 ∉ multiSegSums g from
      fun h => by have := ha _ h; omega)]
    exact hv
  · intro d hd
    have hh := hr d hd
    rw [count_segSums_eq_count_add_multiSegSums] at hh
    omega

lemma full_good {f : ℕ → ℕ} {n : ℕ} {g : List ℕ} :
    g ∈ good f n (f (n+1)) ↔ g ∈ good f (n+1) 0 := by
  rw [mem_good,mem_good]
  simp [cap,greedySum,weightedCap,sumUpTo,mul_comm]

lemma small_good {f : ℕ → ℕ} {n t : ℕ} (ht : t ≤ (n+2)*f 1)
    {g : List ℕ} (hg : g ∈ candidates f n (f (n+1))) (hr : Reserve f n g) :
    g ++ List.replicate t (n+2) ∈ good f (n+1) t := by
  refine AppendLayer.append_replicate_mem_good f (n+1) t
    (full_good.mp (candidate_good le_rfl hg hr)) ?_
  exact fun d hd => (Nat.add_le_add_left ht _).trans (hr d hd)

lemma survivor {f : ℕ → ℕ} {n v : ℕ} (h : (failed f n v).length < (candidates f n v).length) :
    ∃ g ∈ candidates f n v, Reserve f n g := by
  by_contra! hn
  have he : failed f n v = candidates f n v := by
    exact List.filter_eq_self.mpr (fun g hg => by simp [failure,hn g hg])
  rw [he] at h
  exact (lt_irrefl _ h)

#print axioms candidate_good
#print axioms small_good
#print axioms survivor
end Superlinear
