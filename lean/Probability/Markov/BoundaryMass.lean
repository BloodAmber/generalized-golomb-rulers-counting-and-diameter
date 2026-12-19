import Probability.Markov.Mixing

noncomputable section
open Classical Finset RulerMixing RulerWindowTV
namespace Rounding
variable {K : ℕ}

def safe (x : Fin (K+1)) : (n : ℕ) → (Fin n → Fin (K+1)) → Prop
  | 0, _ => True
  | n+1, w => K+1 ≤ x.val+(w 0).val ∧ safe (w 0) n (Fin.tail w)

def missed (x : Fin (K+1)) (n : ℕ) :=
  ∑ w, if safe x n w then (0:ℝ) else markovRunFrom (refChain K) x n w

def strip (x : Fin (K+1)) :=
  univ.filter (fun y : Fin (K+1) => refAllowed K x y ∧ x.val+y.val < K+1)

lemma strip_card (x : Fin (K+1)) : (strip x).card ≤ 3 := by
  have h : (strip x).image Fin.val ⊆ Ico (K-(x.val+2)) (K+1-x.val) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    simp only [strip,mem_filter,refAllowed] at hz
    rw [mem_Ico]
    omega
  have hh := card_le_card h
  rw [card_image_of_injective _ Fin.val_injective] at hh
  refine hh.trans ?_
  rw [Nat.card_Ico]
  omega

lemma total_lower (K : ℕ) : (K+1)^2 ≤ 2*refTotalDeg K := by
  have h : ∑ i : Fin (K+1), (K+1) ≤ ∑ i : Fin (K+1),
      (refDeg K i + refDeg K i.rev) := by
    refine sum_le_sum fun i _ => ?_
    rw [refDeg_eq_min,refDeg_eq_min,Fin.val_rev]
    omega
  rw [sum_add_distrib (f := refDeg K),show (∑ i : Fin (K+1), refDeg K i.rev) =
    ∑ i : Fin (K+1), refDeg K i from Equiv.sum_comp (Fin.revPerm) (refDeg K)] at h
  simpa [refTotalDeg,sq,two_mul] using h

lemma split_words {A : Type} [Fintype A] {n : ℕ} (f : (Fin (n+1) → A) → ℝ) :
    ∑ w, f w = ∑ x : A, ∑ w : Fin n → A, f (Fin.cons x w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)) f,Fintype.sum_prod_type]
  rfl

#print axioms strip_card
#print axioms total_lower

lemma miss_step (x : Fin (K+1)) (n : ℕ) :
    missed x (n+1) ≤ (strip x).card * (1/(refDeg K x : ℝ)) +
      ∑ y, (refChain K).trans x y * missed y n := by
  unfold missed
  rw [split_words]
  have he : ((strip x).card : ℝ) * (1/(refDeg K x : ℝ)) =
      ∑ y : Fin (K+1), if refAllowed K x y ∧ x.val+y.val < K+1
        then 1/(refDeg K x : ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  simp only [safe,Fin.cons_zero,Fin.tail_cons,markovRunFrom]
  by_cases ha : K+1 ≤ x.val+y.val
  · simp only [ha,true_and,not_lt.mpr ha,and_false,if_false,zero_add,mul_sum,mul_ite,mul_zero,le_refl]
  simp only [ha,false_and,if_false,← mul_sum,(isProb_markovRunFrom _ _ _).sum_eq_one,mul_one]
  have h0 : 0 ≤ ∑ w, if safe y n w then (0:ℝ) else markovRunFrom (refChain K) y n w :=
    sum_nonneg (fun w _ => by split; exact le_rfl; exact (isProb_markovRunFrom _ _ _).nonneg _)
  have h1 := mul_nonneg (((refChain K).trans_prob x).nonneg y) h0
  refine le_add_of_le_of_nonneg ?_ h1
  simp [refChain,refTrans,lt_of_not_ge ha]

#print axioms miss_step

lemma boundary (K n : ℕ) :
    (∑ x, refStationary K x * missed x n) ≤ 6*n/((K:ℝ)+1) := by
  induction n with
  | zero => simp [missed,safe]
  | succ n ih =>
    have hz : 0 < (refTotalDeg K : ℝ) := Nat.cast_pos.mpr (refTotalDeg_pos K)
    have he : (∑ x, refStationary K x *
        (∑ y, (refChain K).trans x y * missed y n)) =
        ∑ y, refStationary K y * missed y n := by
      simp only [mul_sum,← mul_assoc]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul]
      exact congrArg (· * missed y n) (congrFun (isStationary_refStationary K).inv y)
    have hb : (∑ x, refStationary K x * ((strip x).card * (1/(refDeg K x:ℝ)))) ≤
        6/((K:ℝ)+1) := by
      calc
        _ ≤ ∑ _ : Fin (K+1), 3/(refTotalDeg K:ℝ) := by
          refine sum_le_sum fun x _ => ?_
          have hd := Nat.cast_pos (α:=ℝ) |>.mpr (refDeg_pos K x)
          unfold refStationary
          have he' : (refDeg K x:ℝ)/refTotalDeg K *
              ((strip x).card * (1/(refDeg K x:ℝ))) = (strip x).card/(refTotalDeg K:ℝ) := by
            field_simp
            ring
          rw [he']
          exact div_le_div_of_nonneg_right (by exact_mod_cast strip_card x) hz.le
        _ ≤ _ := by
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
          have h : ((K:ℝ)+1)^2 ≤ 2*(refTotalDeg K:ℝ) := by exact_mod_cast total_lower K
          rw [← mul_div_assoc,div_le_div_iff₀ hz (by positivity)]
          nlinarith
    refine (sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (miss_step x n)
      ((isProb_refStationary K).nonneg x))).trans ?_
    simp only [mul_add,sum_add_distrib,he]
    push_cast
    exact (add_le_add hb ih).trans_eq (by ring)

#print axioms boundary
end Rounding
