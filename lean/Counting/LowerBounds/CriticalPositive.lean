import Counting.LowerBounds.CriticalLocalLower
import Counting.LowerBounds.DeletionPoint

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

open Deletion
lemma Profile.positive_fixed (hf : Profile f s) (hd : 0 < d+s/6)
    (hm : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 d)) :
    ∀ᶠ n in atTop, 0 < (fixed n f (m n)).card ∧
      countFor (wide f) n (m n) ≤ (fixed n f (m n)).card := by
  classical
  have ht : -d < 2*√(π^2/6)*√(d+s/6)-d := by
    linarith [show 0 < 2*√(π^2/6)*√(d+s/6) by positivity]
  have hh := log_limit.comp (layer_limit one_pos)
  filter_upwards [hf.local_lower hd hm ht,(layer_limit one_pos).eventually positive,
    hh.eventually (eventually_ge_atTop (2*|d|+2))] with n hn hp hl
  let K := layer 1 n
  have hk : 0 < (K:ℝ) := hp.1
  have hy : 0 < log K := hp.2
  change 2*|d|+2 ≤ log K at hl
  have he : d*size K ≤ mainTerm 1 K := by
    unfold mainTerm size
    rw [← mul_div_assoc,div_le_iff₀ hy]
    have hs : d ≤ (log K-1/2)*log K/2 := by nlinarith [le_abs_self d,abs_nonneg d]
    linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg (K:ℝ))]
  change mainTerm 1 K + -d*size K < log (countFor (wide f) n (m n)) at hn
  have hc : 1 < (fixed n (wide f) (m n)).card := by
    by_contra! hu
    change mainTerm 1 K + -d*size K < log (max 1 (fixed n (wide f) (m n)).card:ℕ) at hn
    rw [max_eq_left hu,Nat.cast_one,log_one] at hn
    linarith
  have hs : fixed n (wide f) (m n) ⊆ fixed n f (m n) := by
    intro A ha
    obtain ⟨hg,hh⟩ := mem_filter.mp ha
    obtain ⟨hx,hy⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,fun i => (hy i).trans (min_le_left _ _)⟩,hh⟩
  exact ⟨(lt_trans Nat.zero_lt_one hc).trans_le (card_le_card hs),
    (max_eq_right hc.le).trans_le (card_le_card hs)⟩

end RulerInterval.Critical
#print axioms RulerInterval.Critical.Profile.positive_fixed
