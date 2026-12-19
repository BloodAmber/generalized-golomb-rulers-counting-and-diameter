import Probability.Concentration.InventoryTail
import Diameter.Superlinear.SingleDistance

open Classical ExactRuler Filter RulerScaling Adjacency Finset Real Greedy
namespace Superlinear
noncomputable section

theorem long_breach {e : ℝ} (he : 0 < e) :
    ∃ a : ℝ, 0 < a ∧ ∀ (f : ℕ → ℕ) (n v d : ℕ) (W δ : ℝ), 0 < W → 2*(n+2) ≤ d →
      let m := stock f n v
      let b := fun i => (m i:ℝ)
      PeakBound n b ((1+e)*W) δ →
        (((candidates f n v).filter (fun g => decide (breach n b e W g d))).map
          (WordMass.stationaryMass (n+1) m)).sum ≤ exp (-(a*W)) := by
  let s := 2*(1+e)
  have hs : 0 < s := by unfold s; positivity
  let η := (e/2)/s
  have hη : 0 < η := by unfold η; positivity
  let t := log (1+η)
  have ht : 0 < t := log_pos (by linarith)
  have ha : 0 < s*((1+η)*t-η) :=
    mul_pos hs (lt_of_lt_of_le (by positivity) (RulerConcentration.kl_rate_ge_quadratic hη.le))
  refine ⟨_,ha,?_⟩
  intro f n v d W δ hw hd m b q
  let V := (1+e)*W
  let u := 2*V + e/2*W
  have hu : 0 < u := by unfold u V; positivity
  have hv : 0 < V := by unfold V; positivity
  have hηs : η*s = e/2 := div_mul_cancel₀ _ hs.ne'
  have eq : s*((1+η)*t-η)*W = t*u - (exp t-1)*(2*V) := by
    have hex : exp t = 1+η := exp_log (by positivity)
    rw [hex]
    have hsv : 2*V = s*W := by unfold V s; ring
    unfold u
    rw [hsv,← hηs]
    ring
  rw [eq]
  have r := q.regular (by intros; unfold b; positivity)
  refine WordMass.long_tail (d:=d) r hv.le (fun z hz =>
    q.peak z (mem_Icc.mp hz).1 (mem_Icc.mp hz).2) (by omega) ht.le hu _
    ((nodup_validWords _ _).filter _) ?_ ?_
  · intro g hg
    exact (mem_validWords_iff _ (inventoryList_sorted _ _) _).mp (List.mem_filter.mp hg).1
  · intro g hg
    have h := of_decide_eq_true (List.mem_filter.mp hg).2
    exact ((h.resolve_left (fun h' => (not_lt.mpr hd) h'.1)).2).le

end
end Superlinear
#print axioms Superlinear.long_breach
