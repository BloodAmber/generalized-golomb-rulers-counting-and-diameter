import Counting.Inventory.PeakTransfer

noncomputable section
open Real Filter Topology RulerScaling
namespace InventoryBridge

lemma absorb_inventory {p a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
    exp (4*(p+2)*n*log n) * exp (-(a*(n:ℝ)^p/log n)) ≤
      exp (-((a/2)*(n:ℝ)^p/log n)) := by
  have hp' : 0 < (p-1)/2 := by linarith
  have h := (isLittleO_log_rpow_atTop hp').tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have he := (h.pow 2).const_mul (4*(p+2))
  simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < a/2 by positivity)),
    eventually_ge_atTop 2] with n hn hn'
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hl := log_pos hn1
  change 4*(p+2)*(log n / (n:ℝ)^((p-1)/2))^2 < a/2 at hn
  rw [div_pow,← rpow_natCast ((n:ℝ)^((p-1)/2)) 2,← rpow_mul hn0.le,
    show (p-1)/2*(↑(2:ℕ):ℝ) = p-1 by push_cast; ring,← mul_div_assoc,
    div_lt_iff₀ (by positivity),rpow_sub hn0,rpow_one] at hn
  rw [← exp_add,exp_le_exp]
  have hu := mul_lt_mul_of_pos_right hn hn0
  rw [mul_assoc (a/2),div_mul_cancel₀ _ hn0.ne'] at hu
  apply le_of_mul_le_mul_right _ hl
  rw [add_mul,neg_mul,neg_mul,div_mul_cancel₀ _ hl.ne',div_mul_cancel₀ _ hl.ne']
  linarith

theorem super_transfer {p c a : ℝ} {f : ℕ → ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Tendsto (fun i : ℕ => f i/(i:ℝ)^p) atTop (𝓝 c)) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ → ℕ, ThickLayer n f (fun i => (b i:ℝ)) →
      ∀ bad : List ℕ → Bool,
      let W := Adjacency.validWords (n+2) (Adjacency.inventoryList b (n+1))
      ((W.filter bad).map (WordMass.stationaryMass (n+1) b)).sum ≤
        exp (-(a*(n:ℝ)^p/log n)) →
      0 < W.length ∧ ((W.filter bad).length:ℝ)/W.length ≤ exp (-((a/2)*(n:ℝ)^p/log n)) := by
  filter_upwards [uniform_peak hp hc hf (by norm_num : (0:ℝ)<1/2) (by norm_num),
    cost_bound hp (by positivity : 0 < (1+1/2)*c),absorb_inventory hp ha] with n hn hu hv
  intro b hb bad W hbad
  constructor
  · by_contra! h
    have hz : W.length = 0 := Nat.eq_zero_of_le_zero h
    have h0 := normalized_count (n:=n+1) (b:=b) (by omega) (hn _ hb).pos (hn _ hb).strict
    unfold W at hz
    rw [hz] at h0
    norm_num at h0
  exact (peak_transfer (hn _ hb) bad (exp_pos _).le hbad).trans
    ((mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans hv)

#print axioms super_transfer
end InventoryBridge
