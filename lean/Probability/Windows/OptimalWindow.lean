import Counting.Optimal.EntropyGap

noncomputable section
open Classical Greedy Real RulerEntropy RulerMixing RulerWindowTV
namespace LMScale

def windowError {m K : ℕ} (r s : ℕ) (S : Finset (Fin m → Fin (K+1))) : ℝ :=
  let μ := fun x => if x ∈ S then (1:ℝ)/S.card else 0
  (∑ i ∈ Finset.range (m-r+1), condWindowTVToTarget r s μ
    (markovPathFromDist (refChain K) (refStationary K) r) i) / ((m-r+1 : ℕ) : ℝ)

theorem optimal_window {K t m r s : ℕ} (ht : t ≤ K) (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (hm : m = K*(K+1)/2+t) {S : Finset (Fin m → Fin (K+1))}
    (ha : ∀ x ∈ S, Attains K t x)
    (hc : classes K t ⊆ S.image (fun x => unoriented (gaps x)))
    (hs : 1 ≤ s) (hr : 2*r ≤ m) :
    windowError r s S ≤ (s:ℝ)/((m-r+1:ℕ):ℝ) +
      √(80*((r+s:ℕ):ℝ)/base K^18) + (3/4:ℝ)^(s/2) := by
  have hh : (classes K t).card ≤ S.card :=
    (Finset.card_le_card hc).trans Finset.card_image_le
  obtain ⟨hp,_,hg⟩ := entropy_gap ht hk hl
  have hS := Finset.card_pos.mp ((Nat.cast_pos.mp hp).trans_le hh)
  have hd := discrete_window t hm hS ha hs (show r ≤ m by omega)
  refine hd.trans (add_le_add (add_le_add le_rfl (Real.sqrt_le_sqrt ?_)) le_rfl)
  have hlog := log_le_log hp (Nat.cast_le.mpr hh)
  have hd0 : (0:ℝ) < ((m-r+1:ℕ):ℝ) := by positivity
  have hx0 : 0 < base K := exp_pos _
  have h4 : base K^240 ≤ 4*((m-r+1:ℕ):ℝ) := by
    rw [show 240 = 120*2 by decide,pow_mul,base_pow K (by omega)]
    have : K^2+1 ≤ K*(K+1) := by nlinarith
    exact_mod_cast (show K^2 ≤ 4*(m-r+1) by omega)
  have hfrac : (log (denom K t)-log (S.card:ℝ))/(2*((m-r+1:ℕ):ℝ)) ≤ 80/base K^18 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (40*base K^222)*base K^18 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 40*base K^240 := by ring
      _ ≤ _ := by linarith
  simpa only [← mul_div_assoc,mul_comm (80:ℝ)] using
    mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg (α:=ℝ) (r+s))

#print axioms optimal_window
end LMScale
