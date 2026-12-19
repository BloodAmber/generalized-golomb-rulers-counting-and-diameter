import Diameter.Scaling.LinearEnvelope
import Diameter.Scaling.ProfilePower

noncomputable section
namespace RulerScaling

def core (b : ℕ → ℝ) := fun j => b (j+1)

lemma core_prefix (b : ℕ → ℝ) (n : ℕ) :
    prefixSum b (n+1) = b 1 + prefixSum (core b) n := by
  induction n with
  | zero => simp [prefixSum_succ,prefixSum_zero]
  | succ n ih =>
    rw [prefixSum_succ,ih,prefixSum_succ (core b)]
    simp [core,add_assoc]

lemma core_excess {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (b : ℕ → ℝ) :
    excess (i+j+2) b (i+1) =
      excess (i+j) (core b) i + (b (i+j+1)-b 1) := by
  unfold excess totalMass
  rw [show i+j+2-1=i+j+1 by omega,prefixSum_succ b (i+j),
    show i+j+2-(i+1)-1=j by omega,show i+j-i-1=j-1 by omega,
    show i+1-1=i by omega]
  have h (n : ℕ) (hn : 1 ≤ n) : prefixSum b n = b 1 + prefixSum (core b) (n-1) := by
    simpa [Nat.sub_add_cancel hn] using core_prefix b (n-1)
  rw [h (i+j) (by omega),h i hi,h j hj]
  ring

lemma ratio_coefficient {η : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hη : η ≤ 1/(12*d:ℝ)) :
    1+η ≤ (1+1/(2*d:ℝ))*(1-2*η) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h1 := (le_div_iff₀ (by positivity)).mp hη
  have h2 : η ≤ 1/12 := hη.trans (by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith)
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith

lemma core_equal {i j : ℕ} {b f : ℕ → ℝ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hf : ∀ a, 1 ≤ a → a ≤ i+j → b a = f a) :
    excess (i+j) (core b) i = excess (i+j) (core f) i := by
  have h (m : ℕ) (hm : m < i+j) : prefixSum (core b) m = prefixSum (core f) m := by
    refine Finset.sum_congr rfl fun a ha => hf (a+1) (by omega) ?_
    have := (Finset.mem_Icc.mp ha).2
    omega
  unfold excess totalMass
  rw [h (i+j-1) (by omega),h (i-1) (by omega),h (i+j-i-1) (by omega)]

lemma envelope_ratio {i j d : ℕ} {b f : ℕ → ℝ} {η D : ℝ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hd : 1 ≤ d)
    (hη : 0 ≤ η) (he : η ≤ 1/(12*d:ℝ)) (hD : 0 < D)
    (hf : ∀ a, 1 ≤ a → a ≤ i+j → b a = f a)
    (h : Envelope (core f) (max i j) η D) (ht : b 1 ≤ b (i+j+1)) :
    0 < excess (i+j+2) b (i+1) ∧
    b (i+1) / excess (i+j+2) b (i+1) ≤ (1+1/(2*d:ℝ))/(j:ℝ) := by
  have h0 : 0 < 1-2*η := by
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have : η ≤ 1/12 := he.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    linarith
  have h1 := (mirrored_lower hi hj hη hD.le h).trans
    (le_add_of_nonneg_right (sub_nonneg.mpr ht))
  rw [← core_equal hi hj hf,← core_excess hi hj b] at h1
  have hp : 0 < excess (i+j+2) b (i+1) := lt_of_lt_of_le (by positivity) h1
  refine ⟨hp,(div_le_div_iff₀ hp (by positivity)).mpr ?_⟩
  calc
    _ ≤ (1+η)*D*i*j := by
      rw [hf (i+1) (by omega) (by omega)]
      exact mul_le_mul_of_nonneg_right (h.1 i hi (le_max_left _ _)) (by positivity)
    _ ≤ ((1+1/(2*d:ℝ))*(1-2*η))*D*i*j := by
      gcongr
      exact ratio_coefficient hd he
    _ = (1+1/(2*d:ℝ))*((1-2*η)*D*i*j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

#print axioms envelope_ratio
end RulerScaling
