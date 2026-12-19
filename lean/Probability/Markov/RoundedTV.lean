import Diameter.Grid.CellDominance

noncomputable section
open Classical Finset MeasureTheory RulerMixing RulerWindowTV
namespace Rounding

lemma tv_charge {A : Type} [Fintype A] {p q : A → ℝ} (hp : IsProb p) (hq : IsProb q)
    (f : A → ℝ) (h0 : ∀ a, 0 ≤ f a) (h : ∀ a, p a - q a ≤ f a) :
    tv p q ≤ ∑ a, f a := by
  rw [tv_eq_event_diff hp hq,← sum_sub_distrib]
  exact (sum_le_sum fun a _ => h a).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => h0 a))

lemma longer (K n : ℕ) :
    tv (discrete K (n+2)) (rounded K (n+1)) ≤ 6*((n:ℝ)+1)/((K:ℝ)+1) := by
  have hp := isProb_markovPathFromDist (refChain K) (isProb_refStationary K) (n+2)
  have hq := rounded_prob K (n+1)
  let f := fun w : Fin (n+2) → Fin (K+1) =>
    if safe (w 0) (n+1) (Fin.tail w) then 0 else discrete K (n+2) w
  refine (tv_charge hp hq f (fun a => ?_) (fun a => ?_)).trans ?_
  · unfold f
    split
    · exact le_rfl
    · exact hp.nonneg _
  · unfold f
    split
    · exact sub_nonpos.mpr (dominance n _ ‹_›)
    · exact sub_le_self _ (hq.nonneg _)
  · rw [split_words]
    simp only [f,discrete,markovPathFromDist,Fin.cons_zero,Fin.tail_cons]
    have hb := boundary K (n+1)
    simp only [missed,mul_sum,mul_ite,mul_zero,Nat.cast_add,Nat.cast_one] at hb
    exact hb

lemma single (K : ℕ) :
    tv (discrete K 1) (rounded K 0) ≤ 6/((K:ℝ)+1) := by
  have hp := isProb_markovPathFromDist (refChain K) (isProb_refStationary K) 1
  have hq := rounded_prob K 0
  refine (tv_charge hp hq (fun _ => 6/((K:ℝ)+1)^2) (fun _ => by positivity)
    (fun w => ?_)).trans ?_
  · have h1 : 2/((K:ℝ)+1)^2 * (w 0).val ≤ rounded K 0 w := by
      unfold rounded
      refine mul_le_mul_of_nonneg_left (unit_lower (w 0) (by positivity)
        (first_int _ (regular K 0 (Fin.tail w))) (fun y =>
          Set.indicator_nonneg (fun z _ => ((regular K 0 (Fin.tail w)).bounds z).1) y)
          (fun y hy => ?_)) (by positivity)
      rw [first,Set.indicator_of_mem hy,density]
      exact hy.1.le.trans (le_max_left _ _)
    have hz := Nat.cast_pos (α:=ℝ) |>.mpr (refTotalDeg_pos K)
    have h2 : 1/(refTotalDeg K:ℝ) ≤ 2/((K:ℝ)+1)^2 := by
      rw [div_le_div_iff₀ hz (by positivity),one_mul]
      exact_mod_cast total_lower K
    have h3 : (refDeg K (w 0):ℝ) ≤ (w 0).val+3 := by
      exact_mod_cast (refDeg_eq_min K (w 0)).trans_le (min_le_left _ _)
    have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
    rw [markovPathFromDist,markovRunFrom,mul_one,refStationary]
    simp only [div_eq_mul_inv] at h1 h4 ⊢
    linarith only [h1,h4]
  · simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,pow_one,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by field_simp; ring)

#print axioms single
#print axioms longer

def target (K : ℕ) : (r : ℕ) → (Fin r → Fin (K+1)) → ℝ
  | 0 => discrete K 0
  | n+1 => rounded K n

theorem rounded_tv (K r : ℕ) : tv (discrete K r) (target K r) ≤ 6*r/((K:ℝ)+1) := by
  match r with
  | 0 => simp [target,tv]
  | 1 => simpa [target] using single K
  | n+2 =>
    refine (longer K n).trans ?_
    push_cast
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

#print axioms rounded_tv
end Rounding
