import IntervalRows
import Mixing

namespace RulerInterval
open Real Finset RulerMixing
noncomputable section
variable {K : ℕ} {δ : ℝ}
local notation "H" => height K δ
local notation "β" => rate K δ

def clip (K x : ℕ) : Fin (K+1) := ⟨min (x-1) K,by omega⟩

lemma central_degree (h : Ready K δ) (hs : 3 ≤ δ^2*K) (y : ℕ) :
    exp (-δ)*refDeg K (clip K y) ≤ H y := by
  have hp := h.pos
  have ht : (refDeg K (clip K y):ℝ) ≤ H y + 3 := by
    unfold height
    apply le_trans _ (add_le_add_right (le_max_right _ _) _)
    rw [refDeg_eq_min]
    unfold clip
    exact_mod_cast (show min (min (y-1) K+3) (K+1) ≤ min y K+3 by omega)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  have hh : δ*K ≤ H y := le_max_left _ _
  linarith [mul_le_mul_of_nonneg_right (add_one_le_exp δ)
    (zero_le_one.trans (h.hp y).le),mul_le_mul_of_nonneg_left hh hp.le]

lemma center_transfer (h : Ready K δ) (hs : 3 ≤ δ^2*K) (y : ℕ)
    (F : ℕ → ℝ) (hn : ∀ x, 0 ≤ F x) :
    (∑ x ∈ Icc (K-y+1) K, term K δ y x * F x) ≤
      H y * ∑ z : Fin (K+1), refTrans K (clip K y) z * F (z.val+1) := by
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
      mul_nonneg (zero_le_one.trans (h.hp y).le)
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
  exact central_degree h hs y

theorem transfer_row (h : Ready K δ) (hs : 3 ≤ δ^2*K) (n y : ℕ)
    (F : ℕ → ℝ) (hn : ∀ x, 0 ≤ F x) {C : ℝ} (hb : ∀ x, F x ≤ C) :
    (∑ x ∈ Icc 1 n, term K δ y x * F x) ≤
      H y * ((∑ z : Fin (K+1), refTrans K (clip K y) z * F (z.val+1))+δ*C) := by
  let G := fun x => term K δ y x * F x
  have ht (x) : 0 ≤ term K δ y x := mul_nonneg (zero_le_one.trans (h.hp x).le) (exp_pos _).le
  have hg (x) : 0 ≤ G x := mul_nonneg (ht x) (hn x)
  have hc := (hn 0).trans (hb 0)
  have hh (S : Finset ℕ) : ∑ x ∈ S, G x ≤ (∑ x ∈ S, term K δ y x)*C := by
    rw [sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x) (ht x)
  have ha : (∑ x ∈ Icc 1 (K-y), term K δ y x) +
      (∑ x ∈ Icc (K+1) n, term K δ y x) ≤ H y * δ := by
    have h1 := (sum_le_sum (fun x hx => h.near y hx)).trans (backward_series h.bp h.bs _)
    have h2 : ∑ x ∈ Icc (K+1) n, term K δ y x ≤ K*(exp (-(β*K))/β) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (forward_series h.bp K n) h.kpos.le)
      rw [mul_sum]
      exact sum_le_sum fun x hx => h.far (mem_Icc.mp hx).1 y
    linarith [h.absorb y,mul_le_mul_of_nonneg_left (add_one_le_exp (-δ))
      (zero_le_one.trans (h.hp y).le)]
  apply le_trans (split_ranges G hg n K)
  have ht' : ∑ x ∈ Icc (K-y+1) K, G x ≤ _ := center_transfer h hs y F hn
  linarith [split_ranges G hg K (K-y),hh (Icc 1 (K-y)),hh (Icc (K+1) n),
    mul_le_mul_of_nonneg_right ha hc]

end
end RulerInterval
#print axioms RulerInterval.center_transfer
#print axioms RulerInterval.transfer_row
