import Diameter.SmallExponent.CellAverage
noncomputable section
namespace RulerGrid
open Real Finset Classical
variable {p : ℝ} {K W N : ℕ}
def budget (p : ℝ) (K : ℕ) := ((K:ℝ)^2/4)^p
def price (p : ℝ) (K : ℕ) := (K:ℝ)^2*budget p K
def loadMass (p : ℝ) (K : ℕ) := (1-3/(K:ℝ))*K*budget p K

lemma load_pos (p : ℝ) (hk : 3 < K) : 0 < loadMass p K := by
  have hk0 : 0 < (K:ℝ) := by positivity
  have h : 0 < 1-3/(K:ℝ) := sub_pos.mpr ((div_lt_one hk0).mpr (by
    exact_mod_cast hk))
  unfold loadMass budget
  positivity

lemma averaged_program (hp : 0 < p) (hk : 3 < K) (hk' : 8*p*K ≤ 1)
    (hw : 0 < W) {w : Finset ℕ → ℝ} (ht : Target K W w) :
    optimum W p (loadMass p K) ≤ price p K / W := by
  have hk0 : 0 < K := by omega
  have hb : 0 < budget p K := by unfold budget; positivity
  have hpr : 0 < price p K := by unfold price; positivity
  have hf : feasible W p (W/price p K) w := by
    refine ⟨ht.1,fun d hd => ?_⟩
    apply (ht.2.2.2 d hd).trans
    have hx : 1 ≤ (d:ℝ)/K*K := by
      rw [div_mul_cancel₀ _ (by positivity)]
      exact_mod_cast hd
    apply (mul_le_mul_of_nonneg_left (harmonic_cover hp hk0 hk' (by positivity) hx)
      (by positivity : 0 ≤ (W:ℝ)/(K:ℝ)^2)).trans_eq
    rw [show 4*((d:ℝ)/K)/K = (d:ℝ)/((K:ℝ)^2/4) by ring,
      div_rpow (by positivity) (by positivity),price,budget]
    ring
  have hs : (W:ℝ)/price p K*loadMass p K ≤ mass W w := by
    apply le_trans _ ht.2.2.1
    apply le_of_eq
    unfold price loadMass
    field_simp
    <;> ring
  have hl := scaled_bound hf (by positivity) (load_pos p hk) hs
  rw [ht.2.1,mul_comm,← le_div_iff₀ (by positivity)] at hl
  simpa [div_div_eq_mul_div] using hl

theorem harmonic_lp (hp : 0 < p) (hk : 3 < K) (hk' : 8*p*K ≤ 1) (hn : 0 < N) :
    optimum (N*K.factorial*K) p (loadMass p K) ≤ price p K / (N*K.factorial*K:ℕ) := by
  have hk0 : 0 < K := by omega
  have hh : ∀ i ∈ range K, ∃ w, Menu K (N*K.factorial*K) (i+1) w :=
    fun i hi => menu_all hk0 hn (Nat.succ_pos i) (mem_range.mp hi)
  choose! f hf using hh
  obtain ⟨w,hw⟩ := average_menu hk0 f hf
  exact averaged_program hp hk hk' (by positivity) hw

end RulerGrid
#print axioms RulerGrid.harmonic_lp
