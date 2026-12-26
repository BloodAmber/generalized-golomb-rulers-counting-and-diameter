import Counting.Complements.StablePoisson
import Counting.Exact.FreeProduct

namespace ComplementPairs.Stage.Threshold
open Adjacency Finset Greedy Real ExactRuler LMScale
noncomputable section

variable {K t : ℕ}

lemma included (K t : ℕ) :
    (good lmCap (K+1) t).length ≤
      (passing (K+2) (K+1) (validWords (K+2) (gaps K t))).length := by
  unfold passing
  rw [← List.toFinset_card_of_nodup (no_duplicates _ _ _),
    ← List.toFinset_card_of_nodup ((nodup_validWords _ _).filter _)]
  apply card_le_card
  intro l hl
  have hg := List.mem_toFinset.mp hl
  have hc := ((mem_good _ _ _ _).mp hg).1.2.2 (K+2)
  rw [good,proposals,stock_list,List.mem_filter] at hg
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hg.1,decide_eq_true (by
    simpa [lmCap] using hc)⟩)

theorem ruler_loss (hk : 3 ≤ K) (ht : t ≤ K)
    (hn : 0 < (good lmCap (K+1) t).length)
    (hg : 1 ≤ t) :
    2 * ((Marks.rulers (K*(K+1)/2+t)).ncard : ℝ) ≤
      (validWords (K+2) (gaps K t)).length * exp (price K t) := by
  have hc : (good lmCap (K+1) t).length = 2*(Marks.rulers (K*(K+1)/2+t)).ncard := by
    have h : LMScale.minima (K*(K+1)/2+t) = ↑(classes K t) := by
      rw [← cap_lmCap_eq]
      ext a
      simp [LMScale.minima, classes, mem_minimal lmCap (K+1) t hn]
    rw [Marks.all_sets,Set.ncard_image_of_injOn (Marks.no_collision _),h,
      Set.ncard_coe_Finset,free_count hk]
  have hi := included K t
  have hl : 0 < (validWords (K+2) (gaps K t)).length :=
    (hn.trans_le hi).trans_le (List.length_filter_le _ _)
  have hu := (div_le_iff₀ (Nat.cast_pos.mpr hl : (0:ℝ) < _)).mp
    (poisson_tail (by omega) ht hg hl)
  rw [mul_comm _ (exp _)]
  apply le_trans _ hu
  rw [hc] at hi
  exact_mod_cast hi

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.ruler_loss
