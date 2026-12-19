import Counting.Relative.RelativeLayer

noncomputable section
namespace RulerInterval.Relative
open Filter Topology Real Greedy LMScale

def oriented (K t : ℕ) :=
  bySpan (K*(K+1)/2+t) (greedySum lmCap (K+1) t) (cutoff K)

theorem optimal_rate : ∀ᶠ K : ℕ in atTop, ∀ t ≤ K,
    let m := K*(K+1)/2+t
    let ratio := ((oriented K t).card:ℝ)/(2*(Marks.rulers m).ncard)
    1 ≤ ratio ∧ ratio ≤ 1+exp (-((K:ℝ)^2/4)) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp small_error
  filter_upwards [eventually_ge_atTop 100000,eventually_ge_atTop B,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 12000000)] with K hk hb hl
  intro t ht m ratio
  obtain ⟨hkm,_,hcap⟩ := inventory_size (by omega) ht (show m = _ from rfl)
  obtain ⟨hp,ha⟩ := abundant (by omega) ht hl (show m = _ from rfl) (hB m (hb.trans hkm))
  obtain ⟨hs,hb'⟩ := span_sandwich (D:=cutoff K) (S:=greedySum lmCap (K+1) t) hcap
  have h := relative_bound (by exact_mod_cast hk) (span_size hk ht) (le_refl _)
    hs hb' hp ha
  have he := LMTransfer.greedy_count (K:=K) (t:=t) (by omega) hp
  rw [he,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

theorem optimal_relative (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K => ((oriented K (t K)).card:ℝ) /
      (2*(Marks.rulers (K*(K+1)/2+t K)).ncard)) atTop (𝓝 1) := by
  apply ratio_limit (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [optimal_rate,ht] with K h h'
  exact h _ h'

end RulerInterval.Relative
#print axioms RulerInterval.Relative.optimal_rate
#print axioms RulerInterval.Relative.optimal_relative
