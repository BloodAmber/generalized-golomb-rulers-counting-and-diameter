import Probability.Markov.Mixing
import Foundations.Saturation

noncomputable section
open Greedy Saturation RulerMixing RulerWindowTV
namespace RulerEntropy
variable {m K : ℕ}

def gaps (x : Fin m → Fin (K+1)) := List.ofFn (fun i => (x i).val + 2)
def cost (g : List ℕ) := (g.map (fun d => ((d+1 : ℕ) : ℝ))).prod

lemma gaps_cons (x : Fin (m+1) → Fin (K+1)) :
    gaps x = ((x 0).val + 2) :: gaps (Fin.tail x) := by
  unfold gaps
  rw [List.ofFn_succ]
  rfl

lemma cost_cons (d : ℕ) (g : List ℕ) : cost (d::g) = ((d+1 : ℕ) : ℝ)*cost g := by
  simp [cost]

lemma cost_pos (g : List ℕ) : 0 < cost g := by
  induction g with
  | nil => simp [cost]
  | cons d l ih => rw [cost_cons]; positivity

theorem run_bound (a : Fin (K+1)) (x : Fin m → Fin (K+1))
    (ha : AdjSumGe (K+2) ((a.val+2)::gaps x)) :
    1 ≤ cost ((a.val+2)::gaps x) * markovRunFrom (refChain K) a m x := by
  induction m generalizing a with
  | zero => simp [gaps,cost,markovRunFrom]; positivity
  | succ m ih =>
    rw [gaps_cons, AdjSumGe] at ha
    have h : refAllowed K a (x 0) := by unfold refAllowed; omega
    have ht : (refChain K).trans a (x 0) = 1 / (refDeg K a : ℝ) := if_pos h
    have hf : (1 : ℝ) ≤ ((a.val + 2 + 1 : ℕ) : ℝ) * (1 / (refDeg K a : ℝ)) := by
      have hp : 0 < (refDeg K a : ℝ) := Nat.cast_pos.mpr (refDeg_pos K a)
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hp,one_mul]
      exact_mod_cast (refDeg_eq_min K a).le.trans (min_le_left _ _)
    rw [gaps_cons,cost_cons,markovRunFrom,ht,mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le hf (ih (x 0) (Fin.tail x) ha.2)

def Attains (K t : ℕ) {m : ℕ} (x : Fin m → Fin (K+1)) : Prop :=
  (∀ d, (segSums (gaps x)).count d ≤ d-1) ∧
    (gaps x).sum = K*(K+1)*(K+2)/3+t*(K+2)

def denom (K t : ℕ) := ((K+1 : ℕ) : ℝ) * cost (greedyList lmCap (K+1) t)

theorem likelihood (t : ℕ) (hm : m = K*(K+1)/2+t)
    (x : Fin m → Fin (K+1)) (hx : Attains K t x) :
    1 ≤ denom K t * markovPathDist (refChain K) m x := by
  have hp : ∀ d ∈ gaps x, 0 < d := by
    intro d hd
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
    exact Nat.succ_pos _
  have hl : (gaps x).length = K*(K+1)/2+t := by simp [gaps,hm]
  have ha := lm_ruler_adjSumGe_of_eq K t _ hp hx.1 hl hx.2
  have perm := (lm_ruler_eq_iff_perm K t _ hp hx.1 hl).mp hx.2
  have hc : cost (gaps x) = cost (greedyList lmCap (K+1) t) := (perm.map _).prod_eq
  rw [denom,← hc]
  cases m with
  | zero => simp [gaps,cost,markovPathDist]
  | succ m =>
    rw [gaps_cons] at ha ⊢
    rw [markovPathDist,mul_mul_mul_comm]
    have h : ((K+1 : ℕ) : ℝ) * (refChain K).init (x 0) = 1 := by
      change ((K+1 : ℕ) : ℝ) * (1 / ((K+1 : ℕ) : ℝ)) = 1
      field_simp
    rw [h,one_mul]
    exact run_bound _ _ ha

#print axioms likelihood

lemma denom_pos (K t : ℕ) : 0 < denom K t :=
  mul_pos (by positivity) (cost_pos _)

theorem cardinality (t : ℕ) (hm : m = K*(K+1)/2+t)
    (S : Finset (Fin m → Fin (K+1))) (ha : ∀ x ∈ S, Attains K t x) :
    (S.card : ℝ) ≤ denom K t := by
  have hp := isProb_markovPathDist (refChain K) m
  have h := Finset.sum_le_sum (s := S) (fun x hx => likelihood t hm x (ha x hx))
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.mul_sum] at h
  have le := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (f := markovPathDist (refChain K) m) (fun x _ _ => hp.1 x)
  exact h.trans (mul_le_of_le_one_right (denom_pos K t).le (le.trans hp.2.le))

theorem discrete_window {r s : ℕ} (t : ℕ) (hm : m = K*(K+1)/2+t)
    {S : Finset (Fin m → Fin (K+1))} (hS : S.Nonempty)
    (ha : ∀ x ∈ S, Attains K t x) (hs : 1 ≤ s) (hrm : r ≤ m) :
    let μ : (Fin m → Fin (K+1)) → ℝ := fun x => if x ∈ S then (1:ℝ)/S.card else 0
    (∑ i ∈ Finset.range (m-r+1), condWindowTVToTarget r s μ
      (markovPathFromDist (refChain K) (refStationary K) r) i) /
        ((m-r+1 : ℕ) : ℝ) ≤
      (s : ℝ) / ((m-r+1 : ℕ) : ℝ) +
      Real.sqrt (((r+s : ℕ) : ℝ) * (Real.log (denom K t) - Real.log (S.card : ℝ)) /
        (2 * ((m-r+1 : ℕ) : ℝ))) + (3/4 : ℝ)^(s/2) := by
  have hp (x) (hx : x ∈ S) : 0 < markovPathDist (refChain K) m x :=
    pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (likelihood t hm x (ha x hx)))
      (denom_pos K t).le
  refine theorem4_refChain_uniform_stationary_condWindow_tv_le hS hp ?_ hs hrm
  intro x hx
  have h := Real.log_nonneg (likelihood t hm x (ha x hx))
  rw [Real.log_mul (denom_pos K t).ne' (hp x hx).ne'] at h
  linarith

#print axioms cardinality
#print axioms discrete_window
end RulerEntropy
