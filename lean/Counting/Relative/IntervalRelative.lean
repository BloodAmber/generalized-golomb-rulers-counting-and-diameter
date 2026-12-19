import Counting.Relative.RelativeRate

noncomputable section
namespace RulerInterval.Relative
open Finset Real Greedy Filter Topology Classical

def truncated (n : ℕ) := sets n (capTo n (cutoff (layer 1 n)))

theorem interval_rate : ∀ᶠ n : ℕ in atTop,
    1 ≤ ((truncated n).card:ℝ)/(sets n lmCap).card ∧
    ((truncated n).card:ℝ)/(sets n lmCap).card ≤ 1 + exp (-((layer 1 n:ℝ)^2/4)) := by
  filter_upwards [lm_lower (show (0:ℝ) < 1/4 by norm_num),
    (layer_limit one_pos).eventually (eventually_ge_atTop 100000)] with n hl hk
  let K := layer 1 n
  have hk' : (100000:ℝ) ≤ K := by exact_mod_cast hk
  have hn : (n:ℝ) ≤ (K:ℝ)^3/2 := by
    have hh : (n:ℝ) ≤ 1*((K:ℝ)+1)^3/3 := (layer_bracket one_pos n).2
    have h1 := mul_le_mul_of_nonneg_left hk' (sq_nonneg (K:ℝ))
    have h2 := mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α:=ℝ) K)
    linarith
  have hd : K ≤ cutoff K := Nat.cast_le.mp (cutoff_ge hk')
  obtain ⟨hsub,hbad⟩ := cut_sandwich (by omega) hd
  have ha : 0 < (sets n lmCap).card := by
    exact card_pos.mpr ⟨∅,by simp [sets,Marks.sorted,Marks.differences]⟩
  apply relative_bound hk' hn (le_refl (cutoff K)) (card_le_card hsub)
    ((card_le_card hbad).trans (card_union_le _ _)) ha
  unfold mainTerm at hl
  unfold K
  linarith

lemma ratio_limit {r K : ℕ → ℝ} (ht : Tendsto K atTop atTop)
    (hr : ∀ᶠ n in atTop, 1 ≤ r n ∧ r n ≤ 1+exp (-(K n ^2/4))) :
    Tendsto r atTop (𝓝 1) := by
  have h := tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (((tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ))).comp ht).atTop_div_const
      (by norm_num : (0:ℝ) < 4)))
  have h' := h.const_add 1
  rw [add_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (hr.mono fun _ h => h.1) (hr.mono fun _ h => h.2)

theorem interval_relative :
    Tendsto (fun n => ((truncated n).card:ℝ)/(sets n lmCap).card) atTop (𝓝 1) :=
  ratio_limit (tendsto_natCast_atTop_atTop.comp (layer_limit one_pos)) interval_rate

end RulerInterval.Relative
#print axioms RulerInterval.Relative.interval_rate
#print axioms RulerInterval.Relative.interval_relative
