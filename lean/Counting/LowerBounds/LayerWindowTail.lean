import Counting.LowerBounds.LayerWindows
import Counting.LowerBounds.LayerTilt
open Superlinear Greedy Finset Real WordMass
noncomputable section
namespace RulerInterval.Layers

def bet (D : Finset ℕ) (Q : ℕ → ℕ → ℝ) (W : ℕ → List ℕ → ℝ) (i : ℕ) (d : ℕ) (t : ℝ) (g : List ℕ) :=
  if g = [] then 1 else |W i g| *
    exp (energy D Q d t g)

variable {k s L : ℕ} {B : Finset ℕ} {w : ℕ → ℝ}
local notation "I" => Icc L (k+s)
local notation "P" => kernel I B w
variable {i : ℕ} {W : ℕ → List ℕ → ℝ}

theorem bet_bound_depth (hs : Profile k s L B w) (hw : Shannon.Law I P W) (hi : i ∈ I) (d : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (A : List (List ℕ)) (nd : A.Nodup)
    (letters : ∀ g ∈ A, ∀ i ∈ g, i ∈ I)
    (n : ℕ) (depth : ∀ g ∈ A, g.length = n) :
    (A.map (bet I P W i d t)).sum ≤ 1 := by
  have hn (g) : 0 ≤ bet I P W i d t g := by unfold bet; split <;> positivity
  change _ ≤ bet I P W i d t []
  refine PrefixTree.tree_bound I _ A nd letters hn ?_
    n depth
  intro p h
  obtain ⟨g,hg,hp⟩ := h
  induction p using List.reverseRecOn with
  | nil =>
    simpa [bet,energy,fullWindows,residual,pending,hw.step,hw.start,abs_of_nonneg (hs.nn hi _)] using
      (hs.stochastic hi).le
  | append_singleton p y _ =>
    have hmem (i) (hi : i ∈ p++[y]) := letters g hg i (hp.subset hi)
    have hy := hmem y (by simp)
    have hle := energy_step hs d ht p y hmem
    apply le_trans _ (mul_le_of_le_one_right (hn (p++[y])) hle)
    rw [mul_sum]
    apply sum_le_sum
    intro z _
    unfold bet
    rw [if_neg (by simp),if_neg (by simp),Law_append hw (p++[y]),List.getLast?_concat,Option.getD_some,abs_mul,abs_of_nonneg (hs.nn hy z),
      exp_sub]
    exact le_of_eq (by field_simp; ring)

theorem window_budget (h : Profile k s L B w) (hw : Shannon.Law I P W) (hi : i ∈ I) (d : ℕ) {V η : ℝ} (hv : 0 < V) (he : 0 < η)
    {S : ℝ} (bound : S ≤ V)
    (A : List (List ℕ)) (nd : A.Nodup)
    (letters : ∀ g ∈ A, ∀ i ∈ g, i ∈ I)
    (n : ℕ) (depth : ∀ g ∈ A, g.length = n)
    (budget_le : ∀ g ∈ A, (g.map (startMean I P d)).sum ≤ S)
    (large : ∀ g ∈ A, S + η*V <
        (fullWindows d g:ℝ)) :
    (A.map (W i)).sum ≤ exp (-(((1+η)*log (1+η)-η)*V/2)) := by
  let t := log (1+η)
  let cost := startMean I P d
  have ht : 0 < t := log_pos (by linarith)
  have hs : t ≤ η := by
    have h := log_le_sub_one_of_pos (show 0 < 1+η by positivity)
    unfold t
    linarith
  have hex : exp t-1 = η := by rw [show exp t = 1+η from exp_log (by positivity)]; ring
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  apply le_trans _ (bet_bound_depth h hw hi d ht.le A nd letters n depth)
  apply sum_compare
  intro g hg
  have hm (i) (hi : i ∈ g) : i ∈ I := letters g hg i hi
  have budget : (g.map cost).sum ≤ S := budget_le g hg
  have he' : S + η*V < (fullWindows d g:ℝ) := large g hg
  have hnn : 0 ≤ S := by
    apply le_trans _ budget
    apply List.sum_nonneg
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact start_nn h d (hm i hi)
  have hne : g ≠ [] := by
    intro h
    rw [h] at he'
    simp only [fullWindows,Nat.cast_zero] at he'
    linarith [mul_pos he hv]
  have hlast : 0 ≤ cost (g.getLast hne) := start_nn h d (hm _ (List.getLast_mem hne))
  have hbd : (g.dropLast.map cost).sum ≤ S := by
    have hadd := congrArg (fun l : List ℕ => (l.map cost).sum) (List.dropLast_append_getLast hne)
    simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at hadd
    linarith
  rw [bet,if_neg hne]
  refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le) ?_
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [exp_le_exp,energy,hex]
  change ((1+η)*t-η)*V/2 ≤ (t*(fullWindows d g:ℝ) + residual I P d t g -
    η*(g.dropLast.map cost).sum)/2
  change S ≤ V at bound
  linarith [residual_nn h d ht.le g hm,mul_le_mul_of_nonneg_left hbd he.le,
    mul_le_mul_of_nonneg_left he'.le ht.le,
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr bound)]


end RulerInterval.Layers
#print axioms RulerInterval.Layers.window_budget
