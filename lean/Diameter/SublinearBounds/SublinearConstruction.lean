import Diameter.SublinearBounds.SublinearDiameterCut

noncomputable section
namespace Sublinear
open Filter Topology Real ExactRuler

theorem construction {p c η τ : ℝ} {f : ℕ → ℕ}
    (hp : 1-1/1000000000 ≤ p) (hp' : p ≤ 1) (hc : 0 < c)
    (he : 0 < η) (he' : 4*η ≤ 1) (ht : 0 < τ) (ht' : τ ≤ 1/1000000)
    (hf : Tendsto (fun i : ℕ => (f i:ℝ)/(i:ℝ)^p) atTop (𝓝 c)) :
    ∀ᶠ K : ℕ in atTop, ∀ m : ℕ, 3 ≤ m →
      (m:ℝ) ≤ (1-4*η)*c*(1/(p+1)-2*τ)*(K:ℝ)^(p+1) →
      ∃ g, Valid f m g ∧ (g.sum:ℝ) <
        c*((K:ℝ)^(p+1+1)/(p+1+1)+5*(K:ℝ)^(p+1)) := by
  have hp0 : 0 < p := by linarith
  filter_upwards [sample_witness hp0 hc he he' ht hf,delay_estimates 1 le_rfl (by decide)
    hp0 hc hc he,eventually_ge_atTop 1] with K hw hr hk m hm3 hm
  let L := ⌊τ*(K:ℝ)⌋₊
  have hl : (L:ℝ) ≤ τ*K := Nat.floor_le (by positivity)
  have hl' : τ*K ≤ (L:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hcut : 1000000*L ≤ K := by
    have h : (1000000:ℝ)*L ≤ K := by
      linarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg K (α:=ℝ))]
    exact_mod_cast h
  let s : Settings := ⟨K,L,1-p,hk,hcut,by linarith,by linarith⟩
  have hsp : 1-s.δ = p := by change 1-(1-p)=p; ring
  have hs := s.mass_sample (τ:=τ) hl
  rw [hsp] at hs
  have hms : (m:ℝ) ≤ (1-4*η)*c*(K:ℝ)^(-s.δ)*s.Z := by
    refine hm.trans ?_
    rw [mul_assoc ((1-4*η)*c),mul_assoc ((1-4*η)*c) ((K:ℝ)^(-s.δ))]
    exact mul_le_mul_of_nonneg_left hs (mul_nonneg (by linarith) hc.le)
  obtain ⟨g,hv,hg⟩ := hw s rfl hsp hl' m hm3 hms m le_rfl
  have hd := s.diameter_cut (gap:=delay K) hc he he' hms (by
    rw [hsp]
    change (delay K:ℝ)+1+8*c ≤ c*(K:ℝ)^p
    simpa [add_comm (1:ℝ)] using hr.1)
  rw [hsp] at hd
  exact ⟨g,hv,hg.trans_le hd⟩

end Sublinear
#print axioms Sublinear.construction
