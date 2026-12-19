import Diameter.SublinearBounds.SublinearLongDecay
import Diameter.SublinearBounds.SublinearThroughTwo

noncomputable section
namespace Sublinear
open Classical Finset RulerWindowTV Real Filter Topology

theorem long_failure_rate {p c η τ : ℝ} {f : ℕ → ℕ}
    (hp : 0 < p) (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1) (ht : 0 < τ)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    ∀ᶠ K : ℕ in atTop, ∀ s : Settings, s.K = K → 1-s.δ = p →
      τ*K ≤ (s.L:ℝ)+1 → ∀ m : ℕ, 3 ≤ m → (m:ℝ) ≤ (1-4*η)*c*(K:ℝ)^(-s.δ)*s.Z →
      ∑ w ∈ univ.filter (fun w : Fin m → s.Letter => s.longFailure f w),
        markovPathDist s.chain m w ≤ 1/(K:ℝ)^4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually
    (lt_mem_nhds (show 9999/10000*c < c by linarith)))
  filter_upwards [long_decay hp hc he,eventually_ge_atTop N,eventually_ge_atTop 100,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (60000/τ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*c))]
    with K hdec hn hk hl h4 s hsk hsp hcut m hm3 hm
  subst K p
  obtain ⟨n,rfl⟩ : ∃ n, m=n+3 := ⟨m-3,by omega⟩
  have hcap (d : ℕ) (hd : 2*s.K < d) :
      9999/10000*c*(d:ℝ)^(1-s.δ) ≤ f d := by
    have h : 9999/10000*c < (f d:ℝ)/(d:ℝ)^(1-s.δ) := hN d (by omega)
    have hd' : 0 < d := by omega
    exact ((lt_div_iff₀ (by positivity)).mp h).le
  have hs : 10000 ≤ s.rateScale := by
    unfold Settings.rateScale
    linarith [(div_le_iff₀ ht).mp hl]
  refine (s.long_sample f hk hc he he' hm hs (Nat.le_ceil _) hdec.1 hcap).trans ?_
  refine (mul_le_mul_of_nonneg_left hdec.2 (Nat.cast_nonneg _)).trans ?_
  have h1 : 1 ≤ (s.K:ℝ) := by exact_mod_cast s.size
  have hk' : 0 < (s.K:ℝ) := by linarith
  have hr : (s.K:ℝ)^(-s.δ) ≤ 1 := by
    simpa using rpow_le_rpow_of_exponent_le h1 (neg_nonpos.mpr s.lower)
  have h2 : ((n+3:ℕ):ℝ) ≤ c*(2*(s.K:ℝ)^2) := by
    refine hm.trans (mul_le_mul ?_ s.Z_upper s.Z_pos.le hc.le)
    exact (mul_le_mul (by nlinarith : (1-4*η)*c ≤ c) hr (by positivity) hc.le).trans
      (by simp)
  rw [Nat.cast_mul]
  calc
    _ ≤ (s.K:ℝ)/4*(2*(s.K:ℝ)^2)*s.K*(2/(s.K:ℝ)^8) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_right
        (by linarith) (by positivity))) hk'.le
    _ = _ := by field_simp; ring

theorem all_distances {p c η τ : ℝ} {f : ℕ → ℕ}
    (hp : 0 < p) (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1) (ht : 0 < τ)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    ∀ᶠ K : ℕ in atTop, ∀ s : Settings, s.K = K → 1-s.δ = p →
      τ*K ≤ (s.L:ℝ)+1 → ∀ m : ℕ, 3 ≤ m → (m:ℝ) ≤ (1-4*η)*c*(K:ℝ)^(-s.δ)*s.Z →
      ∑ w ∈ univ.filter (fun w : Fin m → s.Letter =>
          ∃ d, 0 < d ∧ f d < (Greedy.segSums (s.gaps w)).count d),
        markovPathDist s.chain m w ≤ 4/(K:ℝ)^4 := by
  filter_upwards [through_two hp hc he he' ht hf,long_failure_rate hp hc he he' ht hf]
    with K h1 h2 s hsk hsp hcut m hm3 hm
  subst K
  have h := add_le_add (h1 s rfl hsp hcut m (by omega) hm) (h2 s rfl hsp hcut m hm3 hm)
  rw [← sum_union_inter] at h
  have hn := (isProb_markovPathDist s.chain m).nonneg
  refine le_trans ?_ ((le_add_of_nonneg_right (sum_nonneg (fun w _ => hn w))).trans
    (h.trans (le_of_eq (by ring))))
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => hn w)
  intro w hw
  obtain ⟨d,hd,hbad⟩ := (mem_filter.mp hw).2
  by_cases hl : d ≤ 2*s.K
  · apply mem_union_left
    refine (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ?_
    exact ⟨mem_univ _,d,mem_Icc.mpr ⟨hd,hl⟩,hbad⟩
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,d,lt_of_not_ge hl,hbad⟩)

end Sublinear
#print axioms Sublinear.all_distances
#print axioms Sublinear.long_failure_rate
