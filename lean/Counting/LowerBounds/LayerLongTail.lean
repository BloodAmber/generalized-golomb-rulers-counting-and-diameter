import Counting.LowerBounds.LayerTilt

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}
variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w
open Shannon Real RulerScaling WordMass
variable {i : ℕ} {W : ℕ → List ℕ → ℝ} {t : ℝ}

lemma Profile.tilt_bound (h : Profile k s L B w) (hw : Law J P W) (hi : i ∈ J)
    (ha : 2*k+2 ≤ a) (t : ℝ) (S : List (List ℕ)) (nd : S.Nodup)
    (letters : ∀ g ∈ S, ∀ x ∈ g, x ∈ J) (m : ℕ) (depth : ∀ g ∈ S, g.length = m) :
    (S.map (stake J P W i a t)).sum ≤ 1 := by
  have he : stake J P W i a t [] = 1 := by simp [stake,hw.start,tally,forecast,segSums]
  rw [← he]
  refine PrefixTree.tree_bound J _ S nd letters stake_nn ?_ m depth
  intro p hh
  obtain ⟨g,hg,hp⟩ := hh
  induction p using List.reverseRecOn with
  | nil =>
    rw [he]
    apply le_trans _ (h.stochastic hi).le
    refine sum_le_sum fun x hx => ?_
    have hh : x ≠ a := by have := (mem_Icc.mp hx).2; have := h.narrow; omega
    simp [stake,hw.step,hw.start,abs_of_nonneg (h.nn hi x),tally,forecast,segSums,prefixSums,hh]
  | append_singleton p y _ =>
    have hy := letters g hg y (hp.subset (by simp))
    have hpos (x) (hx : x ∈ p++[y]) : 0 < x :=
      lt_of_lt_of_le h.low (mem_Icc.mp (letters g hg x (hp.subset hx))).1
    simp only [h.stake_step hw hy hpos,← mul_sum]
    exact mul_le_of_le_one_right (stake_nn _) (h.mgf hy a t hpos)

theorem Profile.long_tail (h : Profile k s L B w) (hw : Law J P W) (hi : i ∈ J)
    {c : ℝ} (hc : 1/2 ≤ c) (ha : 2*k+2 ≤ a) (ht : 0 ≤ t)
    (S : List (List ℕ)) (nd : S.Nodup) (letters : ∀ g ∈ S, ∀ x ∈ g, x ∈ J)
    (m : ℕ) (depth : ∀ g ∈ S, g.length = m)
    (adj : ∀ g ∈ S, AdjOk (k+1) g)
    (hv : ∀ g ∈ S, ∀ j ∈ J, (g.count j:ℝ) ≤ c*M j)
    (hb : ∀ g ∈ S, ∀ j ∈ Ioc k (k+6*s), (segSums g).count j ≤ 2*j)
    {u : ℝ} (bad : ∀ g ∈ S, u ≤ ((segSums g).count a:ℝ)) :
    (S.map (W i)).sum ≤ exp (-(t*u-(exp t-1)*(c*(min a (4*k):ℕ)))) := by
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  apply le_trans _ (h.tilt_bound hw hi ha t S nd letters m depth)
  apply sum_compare
  intro g hg
  have hle : tally (forecast J P a) g.dropLast ≤ tally (forecast J P a) g := by
    cases g using List.reverseRecOn with
    | nil => simp
    | append_singleton p y =>
      rw [List.dropLast_concat,tally_snoc]
      apply le_add_of_nonneg_right
      have hy := letters _ hg y (by simp)
      simp only [forecast,List.append_eq_nil_iff,List.cons_ne_nil,and_false,if_false,
        List.getLast?_concat,Option.getD_some]
      apply sum_nonneg
      intro x _
      split
      · exact h.nn hy x
      exact le_rfl
  have hbd := hle.trans (h.long hc ha (adj g hg) (letters g hg) (hv g hg) (hb g hg))
  unfold stake
  apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_sub
    (mul_le_mul_of_nonneg_left (bad g hg) ht)
    (mul_le_mul_of_nonneg_left hbd (sub_nonneg.mpr (one_le_exp ht))))) (abs_nonneg _)

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.long_tail
