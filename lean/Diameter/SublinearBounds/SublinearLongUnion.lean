import Diameter.SublinearBounds.SublinearLongFinite

noncomputable section
namespace Sublinear.Settings
open Finset Real Greedy RulerWindowTV Classical
variable (s : Settings) {n m d gap N : ℕ} {u η t T : ℝ}

lemma segment_max (w : Fin m → s.Letter) (hd : d ∈ segSums (s.gaps w)) :
    d ≤ m*s.K := by
  obtain ⟨p,l,q,he,_,hs⟩ := Saturation.mem_segSums_iff.mp hd
  have h : (s.gaps w).sum ≤ m*s.K := by
    rw [gaps,List.sum_ofFn]
    simpa using (sum_le_sum (s:=univ) fun j _ => (mem_Icc.mp (s.index (w j))).2)
  rw [he,List.sum_append,List.sum_append] at h
  omega

theorem long_union (hk : 100 ≤ s.K) (hu : 0 ≤ u) (f : ℕ → ℕ)
    (hN : 0 < N) (he : 0 < η) (hg : 40*log s.K ≤ (gap:ℝ))
    (B : ℕ → ℝ)
    (hB : ∀ d, 2*s.K < d → s.longCut d n gap N η t ≤ s.rateScale * B d)
    (hT : ∀ d, 2*s.K < d → ((exp u-1)*B d - u*(f d))/2 ≤ T) :
    ∑ w ∈ univ.filter (fun w : Fin (n+3) → s.Letter =>
      ∃ d, 2*s.K < d ∧ f d < (segSums (s.gaps w)).count d),
      markovPathDist s.chain (n+3) w ≤
      (((n+3)*s.K:ℕ):ℝ) * (exp T +
        N * (((2+gap:ℕ):ℝ)*exp (-(log (1+η)*t/((2+gap:ℕ):ℝ))))) := by
  let D := Icc (2*s.K+1) ((n+3)*s.K)
  let U (d : ↥D) := univ.filter (fun w : Fin (n+3) → s.Letter =>
    f d.val < (segSums (s.gaps w)).count d.val)
  have hc : Fintype.card ↥D ≤ (n+3)*s.K := by
    simp only [D,Fintype.card_coe,Nat.card_Icc]
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc) (by positivity))
  apply finite_union _ (isProb_markovPathDist s.chain (n+3)).nonneg _ U
  · intro w hw _
    obtain ⟨d,hd,hbad⟩ := (mem_filter.mp hw).2
    have hm := s.segment_max w (List.count_pos_iff.mp (Nat.zero_lt_of_lt hbad))
    exact ⟨⟨d,mem_Icc.mpr ⟨hd,hm⟩⟩,mem_filter.mpr ⟨mem_univ _,hbad⟩⟩
  · intro d
    have hd : 2*s.K < d.val := (mem_Icc.mp d.property).1
    exact (s.long_finite hk hd hu f hN he hg (hB _ hd)).trans
      (add_le_add (exp_le_exp.mpr (hT _ hd)) le_rfl)

end Sublinear.Settings
#print axioms Sublinear.Settings.long_union
