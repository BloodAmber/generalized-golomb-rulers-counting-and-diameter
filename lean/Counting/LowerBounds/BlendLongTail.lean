import Counting.LowerBounds.BlendLong
import Counting.LowerBounds.BlendTree
open Greedy Adjacency RulerScaling WordMass
noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}

local notation "I" => letters k r
local notation "P" => prob k r
def tilt (k r i : ℕ) (d : ℕ) (t : ℝ) (cost : ℕ → ℝ) (g : List ℕ) : ℝ :=
  if g = [] then 1 else |walk k r i g| *
    exp (t*((segSums g).count d:ℝ) - (exp t-1)*(g.dropLast.map cost).sum)

lemma tilt_nn (k r i : ℕ) (d : ℕ) (t : ℝ) (cost : ℕ → ℝ) (g : List ℕ) :
    0 ≤ tilt k r i d t cost g := by unfold tilt; split <;> positivity

lemma tilt_snoc (h0 : Size k r) (d : ℕ) (t : ℝ) (cost : ℕ → ℝ)
    (g : List ℕ) {y : ℕ} (hy : y ∈ I) (hp : ∀ i ∈ g++[y], 0 < i) (x : ℕ) :
    tilt k r i d t cost (g++[y]++[x]) = tilt k r i d t cost (g++[y]) *
      (P y x * exp (t * increment (g++[y]) d x - (exp t-1)*cost y)) := by
  obtain ⟨hl,hr⟩ := mem_Icc.mp hy
  have h := nn h0 hy x
  unfold tilt
  rw [if_neg (by simp),if_neg (by simp),append,show last i (g++[y]) = y by simp [last],abs_mul,abs_of_nonneg h,
    increment_add _ hp,List.dropLast_concat,List.dropLast_concat,
    List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
  rw [show t * (((segSums (g++[y])).count d:ℝ) + increment (g++[y]) d x) -
    (exp t-1)*((g.map cost).sum + cost y) =
    (t*((segSums (g++[y])).count d:ℝ) - (exp t-1)*(g.map cost).sum) +
    (t*increment (g++[y]) d x - (exp t-1)*cost y) by ring,exp_add]
  ring

theorem tilt_bound_depth (h0 : Size k r)
    (hi : i ∈ I)
    {d : ℕ} (hd : k+2*r < d) {t : ℝ} (ht : 0 ≤ t) (L : List (List ℕ))
    (nd : L.Nodup)
    (letters : ∀ g ∈ L, ∀ i ∈ g, i ∈ I)
    (n : ℕ) (depth : ∀ g ∈ L, g.length = n)
    (adj : ∀ g ∈ L, AdjOk (k+1) g) :
    (L.map (tilt k r i d t (fun y => 2/mass k r y))).sum ≤ 1 := by
  let cost := fun y => 2/mass k r y
  change _ ≤ tilt k r i d t cost []
  refine PrefixTree.tree_bound I _ L nd letters (tilt_nn k r i d t _) ?_
    n depth
  intro p h
  obtain ⟨g,hg,hp⟩ := h
  induction p using List.reverseRecOn with
  | nil =>
    apply le_trans _ (stochastic h0 hi).le
    refine sum_le_sum fun x hx => ?_
    have hh : x ≠ d := ne_of_lt ((mem_Icc.mp hx).2.trans_lt hd)
    simp [tilt,walk,abs_of_nonneg (nn h0 hi x),segSums,prefixSums,hh]
  | append_singleton p y _ =>
    have hy := letters g hg y (hp.subset (by simp))
    have hpos (i : ℕ) (hi : i ∈ p++[y]) : 0 < i := by
      have := h0.pos
      have := (mem_Icc.mp (letters g hg i (hp.subset hi))).1
      omega
    have hle := long_exponential h0 hy (adj_prefix hp (adj g hg)) hpos d ht
    simp only [tilt_snoc h0 d t (fun y => 2/mass k r y) p hy hpos,← mul_sum]
    exact mul_le_of_le_one_right (tilt_nn k r i d t _ _) hle

theorem long_budget_tail (h0 : Size k r) (hi : i ∈ I) {V : ℝ}
    {d : ℕ} (hd : k+2*r < d) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u)
    (L : List (List ℕ)) (nd : L.Nodup)
    (letters : ∀ g ∈ L, ∀ i ∈ g, i ∈ I)
    (n : ℕ) (depth : ∀ g ∈ L, g.length = n)
    (adj : ∀ g ∈ L, AdjOk (k+1) g)
    (budget_le : ∀ g ∈ L, (g.map (fun y => 2/mass k r y)).sum ≤ 2*V)
    (large : ∀ g ∈ L, u ≤ ((segSums g).count d:ℝ)) :
    (L.map (walk k r i)).sum ≤ exp (-(t*u - (exp t-1)*(2*V))) := by
  let cost := fun y => 2/mass k r y
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  apply le_trans _ (tilt_bound_depth h0 hi hd ht L nd letters n depth adj)
  apply sum_compare
  intro g hg
  have he := large g hg
  have hne : g ≠ [] := by
    intro hh
    rw [hh] at he
    simp [segSums] at he
    linarith
  have budget : (g.map cost).sum ≤ 2*V := budget_le g hg
  have hh : 0 ≤ cost (g.getLast hne) := div_nonneg (by positivity)
    (positive h0 (letters g hg _ (List.getLast_mem hne))).le
  have hbd : (g.dropLast.map cost).sum ≤ 2*V := by
    have hadd := congrArg (fun l : List ℕ => (l.map cost).sum) (List.dropLast_append_getLast hne)
    simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at hadd
    linarith
  rw [tilt,if_neg hne]
  refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le) ?_
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [exp_le_exp]
  exact sub_le_sub (mul_le_mul_of_nonneg_left he ht)
    (mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr (one_le_exp ht)))


end RulerInterval.Blend
#print axioms RulerInterval.Blend.long_budget_tail
