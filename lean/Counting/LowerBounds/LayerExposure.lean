import Counting.LowerBounds.LayerExceptions
import Probability.Concentration.TiltStep

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}

variable {d : ℕ → ℝ} {F : List ℕ → ℝ}

def fee (d : ℕ → ℝ) (k s a y : ℕ) :=
  if y+s ≤ k then 2/d y - (if a ≤ 2*k+6*s then 1/((k:ℝ)+s) else 0)
  else 4/d y

def rebate (k s a : ℕ) (g : List ℕ) :=
  if a ≤ 2*k+6*s then flags k s g / ((k:ℝ)+s) else 0

lemma credit (k s a : ℕ) (g : List ℕ) : 0 ≤ rebate k s a g := by
  unfold rebate flags
  split_ifs <;> positivity

lemma step_fee (hg : AdjOk (k+1) (g++[y])) (hI : ∀ x ∈ I, x ≤ k+s)
    (hs : s ≤ k) (ha : 2*k+2 ≤ a) (hd : 0 < d y) (hu : d y ≤ (k:ℝ)+s) :
    ((candidates I k a y g).card:ℝ) / d y ≤ fee d k s a y + rebate k s a g := by
  have hn := credit k s a g
  have hh := hd.trans_le hu
  unfold fee
  split
  · next hy =>
      have ht : ((candidates I k a y g).card:ℝ) ≤ 2 := by exact_mod_cast two_low hg hI hy
      have hb := div_le_div_of_nonneg_right ht hd.le
      by_cases h : a ≤ 2*k+6*s
      · rw [if_pos h,rebate,if_pos h,flags]
        split
        · linarith
        · next hne =>
            have hp := WordMass.adj_prefix (show g <+: g++[y] from ⟨[y],rfl⟩) hg
            have hm : ((candidates I k a y g).card:ℝ) ≤ 1 := by
              exact_mod_cast one_low hp hI hy ha h hne
            have ht' := div_le_div_of_nonneg_right hm hd.le
            rw [zero_div,add_zero,show (2:ℝ)/d y = 1/d y+1/d y by ring]
            linarith [one_div_le_one_div_of_le hd hu]
      rw [if_neg h,sub_zero]
      exact hb.trans (le_add_of_nonneg_right hn)
  · have ht : ((candidates I k a y g).card:ℝ) ≤ 4 := by exact_mod_cast four hg hI hs
    exact (div_le_div_of_nonneg_right ht hd.le).trans (le_add_of_nonneg_right hn)

lemma exposure (hI : ∀ x ∈ I, x ≤ k+s)
    (hs : s ≤ k) (ha : 2*k+2 ≤ a) (hd : ∀ y ∈ I, 0 < d y ∧ d y ≤ (k:ℝ)+s)
    (h0 : F [] = 0)
    (hf : ∀ g y, y ∈ I → AdjOk (k+1) (g++[y]) →
      F (g++[y]) ≤ ((candidates I k a y g).card:ℝ)/d y)
    (hg : AdjOk (k+1) g) (hi : ∀ x ∈ g, x ∈ I) :
    tally F g + rebate k s a g ≤ (g.map (fee d k s a)).sum + tally (rebate k s a) g := by
  induction g using List.reverseRecOn with
  | nil => simp [tally,h0]
  | append_singleton g y ih =>
    have hy := hi y (by simp)
    have ht := ih (WordMass.adj_prefix ⟨[y],rfl⟩ hg) (fun x hx => hi x (by simp [hx]))
    have hh := (hf g y hy hg).trans (step_fee hg hI hs ha (hd y hy).1 (hd y hy).2)
    rw [tally_snoc,tally_snoc,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    linarith

end RulerInterval.Layers
#print axioms RulerInterval.Layers.exposure
