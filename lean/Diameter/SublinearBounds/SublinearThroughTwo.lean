import Diameter.SublinearBounds.SublinearDoubleTail

noncomputable section
namespace Sublinear
open Classical Finset RulerWindowTV Real Filter Topology

theorem double_failure_rate {p c η : ℝ} {f : ℕ → ℕ}
    (hp : 0 < p) (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    ∀ᶠ K : ℕ in atTop, ∀ s : Settings, s.K = K → 1-s.δ = p →
      ∀ m : ℕ, 2 ≤ m → (m:ℝ) ≤ (1-4*η)*c*(K:ℝ)^(-s.δ)*s.Z →
      ∑ w ∈ univ.filter (fun w : Fin m → s.Letter => s.doubleFailure f w),
        markovPathDist s.chain m w ≤ 2/(K:ℝ)^4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf.eventually
    (lt_mem_nhds (show (1-η)*c < c by nlinarith)))
  have ha : 0 < η*c/2 := by positivity
  filter_upwards [delay_estimates 2 (by decide) (by decide) hp hc ha he,
    delay_estimates 3 (by decide) le_rfl hp hc ha he,eventually_ge_atTop (N+100)]
    with K h2 h3 hK s hsk hsp m hm2 hm
  subst K p
  have hcap (u : ℕ) (_hu : u ∈ Icc 1 s.K) :
      (1-η)*c*((s.K:ℝ)+u)^(1-s.δ) ≤ f (s.K+u) := by
    have h : (1-η)*c < (f (s.K+u):ℝ)/((s.K+u:ℕ):ℝ)^(1-s.δ) := hN _ (by omega)
    rw [Nat.cast_add] at h
    have := s.size
    exact ((lt_div_iff₀ (by positivity)).mp h).le
  have hs : (delay s.K:ℝ)+1+8*c ≤ η*c/2*(s.K:ℝ)^(1-s.δ) := by
    have hl := h2.1
    push_cast at hl
    linarith
  refine (s.double_tail f (by omega) hm2 hc he he' hm hcap
    (Nat.le_ceil (40*log (s.K:ℝ))) hs rfl).trans ?_
  rw [mul_add]
  exact (add_le_add h2.2 h3.2).trans (le_of_eq (by ring))

theorem through_two {p c η τ : ℝ} {f : ℕ → ℕ}
    (hp : 0 < p) (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1) (ht : 0 < τ)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    ∀ᶠ K : ℕ in atTop, ∀ s : Settings, s.K = K → 1-s.δ = p →
      τ*K ≤ (s.L:ℝ)+1 → ∀ m : ℕ, 2 ≤ m → (m:ℝ) ≤ (1-4*η)*c*(K:ℝ)^(-s.δ)*s.Z →
      ∑ w ∈ univ.filter (fun w : Fin m → s.Letter =>
          ∃ d ∈ Icc 1 (2*K), f d < (Greedy.segSums (s.gaps w)).count d),
        markovPathDist s.chain m w ≤ 3/(K:ℝ)^4 := by
  filter_upwards [short_failure_rate hp hc he he' ht hf,double_failure_rate hp hc he he' hf]
    with K h1 h2 s hsk hsp hcut m hm2 hm
  subst K
  have h := add_le_add (h1 s rfl hsp hcut m hm) (h2 s rfl hsp m hm2 hm)
  rw [← sum_union_inter] at h
  have hn := (isProb_markovPathDist s.chain m).nonneg
  refine le_trans ?_ ((le_add_of_nonneg_right (sum_nonneg (fun w _ => hn w))).trans
    (h.trans (le_of_eq (by ring))))
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => hn w)
  intro w hw
  simp only [mem_filter,mem_univ,true_and] at hw
  obtain ⟨d,hd,hbad⟩ := hw
  have := mem_Icc.mp hd
  by_cases hl : d ≤ s.K
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,d,mem_Icc.mpr (by omega),hbad⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,d-s.K,mem_Icc.mpr (by omega),
      by rwa [show s.K+(d-s.K)=d by omega]⟩)

end Sublinear
#print axioms Sublinear.through_two
