import Counting.Interval.IntervalRows
import Probability.Markov.Mixing

namespace RulerInterval
open Real Finset RulerMixing
noncomputable section
variable {K : ℕ} {δ : ℝ}
local notation "H" => height K δ
local notation "β" => rate K δ

def clip (K x : ℕ) : Fin (K+1) := ⟨min (x-1) K,by omega⟩

def centerMass (K : ℕ) (δ : ℝ) (y : ℕ) :=
  (((min y K:ℕ):ℝ)+3)*exp (-δ)

lemma central_degree (K : ℕ) (δ : ℝ) (y : ℕ) :
    exp (-δ)*refDeg K (clip K y) ≤ centerMass K δ y := by
  rw [centerMass,mul_comm,refDeg_eq_min]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  unfold clip
  exact_mod_cast (show min (min (y-1) K+3) (K+1) ≤ min y K+3 by omega)

lemma center_transfer (h : Ready K δ) (y : ℕ)
    (F : ℕ → ℝ) (hn : ∀ x, 0 ≤ F x) :
    (∑ x ∈ Icc (K-y+1) K, term K δ y x * F x) ≤
      centerMass K δ y * ∑ z : Fin (K+1), refTrans K (clip K y) z * F (z.val+1) := by
  rw [mul_sum]
  let S := Icc (K-y+1) K
  have hv (x) (hx : x ∈ S) : (clip K x).val+1 = x := by
    have := mem_Icc.mp hx
    unfold clip
    simp only
    omega
  have hi : Set.InjOn (clip K) S := by
    intro x hx z hz he
    rw [← hv x hx,he,hv z hz]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (S.image (clip K))) (fun z _ _ =>
      mul_nonneg (by unfold centerMass; positivity)
        (mul_nonneg ((isProb_refTrans K _).nonneg z) (hn _))))
  rw [sum_image hi]
  apply sum_le_sum
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx
  have ha : refAllowed K (clip K y) (clip K x) := by
    simp only [refAllowed,clip]
    omega
  rw [hv x hx,refTrans,if_pos ha,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hn x)
  rw [h.inside (mem_Icc.mpr ⟨by omega,hu⟩),price,if_neg (by simp [mem_Icc];omega),
    neg_zero,exp_zero,mul_one,← mul_div_assoc,mul_one,le_div_iff₀
      (Nat.cast_pos.mpr (refDeg_pos K _))]
  exact central_degree K δ y

theorem transfer_row (h : Ready K δ) (n y : ℕ)
    (F : ℕ → ℝ) (hn : ∀ x, 0 ≤ F x) (hb : ∀ x, F x ≤ 2)
    (hf : (∑ z : Fin (K+1), refTrans K (clip K y) z * F (z.val+1)) = 1) :
    (∑ x ∈ Icc 1 n, term K δ y x * F x) ≤ H y := by
  let G := fun x => term K δ y x * F x
  have ht (x) : 0 ≤ term K δ y x := mul_nonneg (zero_le_one.trans (h.hp x).le) (exp_pos _).le
  have hg (x) : 0 ≤ G x := mul_nonneg (ht x) (hn x)
  have hh (S : Finset ℕ) : ∑ x ∈ S, G x ≤ (∑ x ∈ S, term K δ y x)*2 := by
    rw [sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x) (ht x)
  have ha : (∑ x ∈ Icc 1 (K-y), term K δ y x) +
      (∑ x ∈ Icc (K+1) n, term K δ y x) ≤ 2/(β/2) + K*(exp (-(β*K))/β) := by
    have h1 := (sum_le_sum (fun x hx => h.near y hx)).trans (backward_series (half_pos h.bp) (by linarith [h.bs]) _)
    have h2 : ∑ x ∈ Icc (K+1) n, term K δ y x ≤ K*(exp (-(β*K))/β) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (forward_series h.bp K n) h.kpos.le)
      rw [mul_sum]
      exact sum_le_sum fun x hx => h.far (mem_Icc.mp hx).1 y
    exact add_le_add h1 h2
  apply le_trans (split_ranges G hg n K)
  have ht' : ∑ x ∈ Icc (K-y+1) K, G x ≤ _ := center_transfer h y F hn
  rw [hf,mul_one,centerMass] at ht'
  linarith [split_ranges G hg K (K-y),hh (Icc 1 (K-y)),hh (Icc (K+1) n),
    ha,h.absorb y]

end
end RulerInterval
#print axioms RulerInterval.center_transfer
#print axioms RulerInterval.transfer_row
