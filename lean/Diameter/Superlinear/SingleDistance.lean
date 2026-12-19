import Diameter.Superlinear.StrongEnumeration
import Diameter.Superlinear.DistanceCount

open Classical ExactRuler Filter RulerScaling Adjacency Finset Real
namespace Superlinear
noncomputable section

def singleDistance (f : ℕ → ℕ) (p c : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 → ∃ a : ℝ, 0 < a ∧
    ∀ᶠ n : ℕ in atTop, ∀ v, Usable f n v →
      let m := stock f n v
      let b := fun i => (m i:ℝ)
      let W := c*(n:ℝ)^p
      PeakBound n b ((1+e)*W) ((p-1)/4) →
      ∀ d ∈ Icc (n+2) (inventoryList m (n+1)).sum,
        (((candidates f n v).filter (fun g => decide (breach n b e W g d))).map
          (WordMass.stationaryMass (n+1) m)).sum ≤ exp (-(a*(n:ℝ)^p))

theorem rare_of_single {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) (h : singleDistance f p c) : ∃ a, 0 < a ∧ strongRare f p a := by
  obtain ⟨e,he,hs,hw⟩ := failure_witness hp hc hf
  obtain ⟨a,ha,ht⟩ := h e he hs
  refine ⟨a/2,by positivity,?_⟩
  filter_upwards [hw,ht,absorb_strong hp ha,
    distance_count hp (show 0 < (1+e)*c by positivity)] with n hn hh hu hcount
  intro v hv
  obtain ⟨q,cover⟩ := hn v hv
  let m := stock f n v
  let b := fun i => (m i:ℝ)
  let W := c*(n:ℝ)^p
  let s := Icc (n+2) (inventoryList m (n+1)).sum
  have r := q.regular (by intros; positivity)
  have hmass : ∀ g ∈ candidates f n v, 0 ≤ WordMass.stationaryMass (n+1) m g := by
    intro g hg
    rw [candidates,mem_validWords_iff _ (inventoryList_sorted _ _)] at hg
    exact mass_nonneg r hg.1
  refine le_trans (list_union _ _ s (failure f n) (fun d g => breach n b e W g d)
    hmass ?_) ?_
  · intro g hg
    obtain ⟨d,hd,hd',hd''⟩ := cover g hg
    exact ⟨d,mem_Icc.mpr ⟨hd,hd'⟩,hd''⟩
  · refine le_trans (sum_le_sum (hh v hv q)) ?_
    rw [sum_const,nsmul_eq_mul]
    apply le_trans _ hu
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply hcount m ((p-1)/4)
    rw [mul_assoc]
    exact q

end
end Superlinear
#print axioms Superlinear.rare_of_single
