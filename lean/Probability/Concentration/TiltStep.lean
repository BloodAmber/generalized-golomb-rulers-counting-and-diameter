import Probability.Concentration.PathWeight
import Diameter.Scaling.LongExponential
import Foundations.PrefixTree

open Greedy Adjacency Finset Real RulerScaling
namespace WordMass
noncomputable section

variable {k : ℕ} {m : ℕ → ℕ}
local notation "B" => (fun i => (m i:ℝ))
local notation "P" => transitionKernel (k+1) B
local notation "I" => Icc 1 k
local notation "H" => tailMass (k+1) B

lemma tilt_snoc (r : Regular (k+1) B) (d : ℕ) (t : ℝ) (cost : ℕ → ℝ)
    (g : List ℕ) {y : ℕ} (hy : y ∈ I) (hp : ∀ i ∈ g++[y], 0 < i) (x : ℕ) :
    tilt k m d t cost (g++[y]++[x]) = tilt k m d t cost (g++[y]) *
      (P y x * exp (t * increment (g++[y]) d x - (exp t-1)*cost y)) := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hy
  have h := transitionKernel_nonneg r.size r.nn r.pos r.strict hl hr x
  unfold tilt
  rw [if_neg (by simp),if_neg (by simp),mass_snoc,abs_mul,abs_of_nonneg h,
    increment_add _ hp,List.dropLast_concat,List.dropLast_concat,
    List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
  rw [show t * (((segSums (g++[y])).count d:ℝ) + increment (g++[y]) d x) -
    (exp t-1)*((g.map cost).sum + cost y) =
    (t*((segSums (g++[y])).count d:ℝ) - (exp t-1)*(g.map cost).sum) +
    (t*increment (g++[y]) d x - (exp t-1)*cost y) by ring,exp_add]
  ring

lemma adj_prefix {T : ℕ} {p g : List ℕ} (h : p <+: g) (hg : AdjOk T g) :
    AdjOk T p := by
  obtain ⟨l,rfl⟩ := h
  induction p with
  | nil => trivial
  | cons a p ih =>
    cases p with
    | nil => trivial
    | cons b bs => exact ⟨hg.1,ih hg.2⟩

theorem tilt_bound_depth (r : Regular (k+1) B)
    {C : ℝ} (hc : 0 ≤ C) (peak : ∀ z ∈ I, letterMass (k+1) B z ≤ C)
    {d : ℕ} (hd : k < d) {t : ℝ} (ht : 0 ≤ t) (L : List (List ℕ))
    (nd : L.Nodup)
    (letters : ∀ g ∈ L, ∀ i ∈ g, i ∈ I)
    (n : ℕ) (depth : ∀ g ∈ L, g.length = n)
    (adj : ∀ g ∈ L, AdjOk (k+1) g) :
    (L.map (tilt k m d t (fun y => 2*C/H y))).sum ≤ 1 := by
  let cost := fun y => 2*C/H y
  change _ ≤ tilt k m d t cost []
  refine PrefixTree.tree_bound I _ L nd letters (tilt_nn _ _ _ _ _) ?_
    n depth
  intro p h
  obtain ⟨g,hg,hp⟩ := h
  induction p using List.reverseRecOn with
  | nil => exact tilt_root m hd t cost
  | append_singleton p y _ =>
    have hy := letters g hg y (hp.subset (by simp))
    have hpos (i : ℕ) (hi : i ∈ p++[y]) := (mem_Icc.mp (letters g hg i (hp.subset hi))).1
    have hle := r.long_exponential hy hc peak (adj_prefix hp (adj g hg)) hpos d ht
    simp only [tilt_snoc r d t (fun y => 2*C/H y) p hy hpos,← mul_sum]
    exact mul_le_of_le_one_right (tilt_nn _ _ _ _ _ _) hle

theorem tilt_bound (r : Regular (k+1) B)
    {C : ℝ} (hc : 0 ≤ C) (peak : ∀ z ∈ I, letterMass (k+1) B z ≤ C)
    {d : ℕ} (hd : k < d) {t : ℝ} (ht : 0 ≤ t) (L : List (List ℕ))
    (nd : L.Nodup) (legal : ∀ g ∈ L, g.Perm (inventoryList m k) ∧ AdjOk (k+1) g) :
    (L.map (tilt k m d t (fun y => 2*C/H y))).sum ≤ 1 := by
  have letters (g) (hg : g ∈ L) (i) (hi : i ∈ g) : i ∈ I :=
    mem_Icc.mpr (mem_inventoryList_le _ ((legal _ hg).1.mem_iff.mp hi))
  exact tilt_bound_depth r hc peak hd ht L nd letters (inventoryList m k).length
    (fun g hg => (legal g hg).1.length_eq) (fun g hg => (legal g hg).2)

end
end WordMass
#print axioms WordMass.tilt_bound
#print axioms WordMass.tilt_bound_depth
