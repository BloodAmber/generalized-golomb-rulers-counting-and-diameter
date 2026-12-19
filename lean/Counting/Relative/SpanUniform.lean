import Counting.Relative.AnyPadding

noncomputable section
namespace RulerInterval.Relative
open Greedy Finset LMTransfer Real Filter Topology

lemma oriented_bound {m S : ℕ} (bound : ∀ {r : ℕ} {g : List ℕ},
    g ∈ LMTransfer.layer r S → r ≤ m) :
    directed S = ∑ r ∈ range (m+1), N r S := by
  have aux (k : ℕ) (hk : k ≤ m+S) (h : ∀ {r : ℕ} {g : List ℕ}, g ∈ LMTransfer.layer r S → r ≤ k) :
      ∑ r ∈ range (k+1), N r S = ∑ r ∈ range (m+S+1), N r S := by
      refine sum_subset (range_mono (by omega)) fun r _ hr => ?_
      rw [size,card_eq_zero]
      ext g
      simp only [Finset.not_mem_empty,iff_false]
      intro hg
      exact hr (mem_range.mpr (Nat.lt_succ_of_le (h hg)))
  exact (aux S (by omega) (fun hg => layer_le hg)).trans
    (aux m (by omega) bound).symm

lemma band_lower {K S : ℕ} (hk : 100000 ≤ K) (hl : 12000000 ≤ log K) (h : band K S) :
    exp (mainTerm 1 K-70*loss K) ≤ (directed S:ℝ) ∧ directed S ≤ 2*allSizes (upperGaps K) S := by
  rw [oriented_bound (m:=upperGaps K) (fun hg => band_covers hk h hg),exact_all]
  constructor
  · have hr : K*(K+1)/2+1 ∈ range (upperGaps K+1) := by rw [mem_range,upperGaps]; omega
    have he := single_le_sum (f:=fun r => N r S) (fun _ _ => Nat.zero_le _) hr
    have hp := pad_count (band_arithmetic hk h).1
    exact (span_lower (K:=K) (t:=0) (by omega) hl (by omega) (show K*(K+1)/2 = K*(K+1)/2+0 from rfl)).trans
      (Nat.cast_le.mpr (hp.trans he))
  · exact sum_le_sum fun r _ => Nat.le_add_right _ _

def spanIndex (S : ℕ) := RulerInterval.layer 1 S - 2

lemma spanIndex_limit : Tendsto spanIndex atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [(layer_limit one_pos).eventually (eventually_ge_atTop (b+2))] with S hs
  unfold spanIndex
  omega

lemma span_band {S : ℕ} (hs : 1 ≤ spanIndex S) : band (spanIndex S) S := by
  have he : RulerInterval.layer 1 S = spanIndex S+2 := by unfold spanIndex at *; omega
  have hh := layer_bracket one_pos S
  rw [he] at hh
  push_cast at hh
  unfold band
  constructor <;> linarith [hh.1,hh.2]

theorem uniform_span : ∀ᶠ S : ℕ in atTop,
    let K := spanIndex S
    |(sumShort (horizon K) (upperGaps K) S:ℝ)/(2*(atSpan S).ncard)-1| ≤ exp (-loss K) := by
  filter_upwards [spanIndex_limit.eventually (eventually_ge_atTop 100000),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp spanIndex_limit)).eventually
      (eventually_ge_atTop 12000000)] with S hk hl
  intro K
  have h := span_band (S:=S) (by omega)
  have ha := band_arithmetic hk h
  rw [(orbits_bounded (m:=upperGaps K) (S:=S) (fun hg => band_covers hk h hg)).2]
  obtain ⟨hb,hc⟩ := band_lower hk hl h
  exact bounded_span hk hl ha.2.2.1 ha.2.2.2 (hb.trans (by exact_mod_cast hc))

end RulerInterval.Relative
#print axioms RulerInterval.Relative.uniform_span
