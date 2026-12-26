import Counting.Complements.SteinStock
import Counting.Complements.SteinAtom
import Counting.Complements.StableVariance
import Mathlib.Analysis.Calculus.Deriv.Polynomial
namespace ComplementPairs.Stage.Threshold
open Polynomial Adjacency Finset Greedy Real RulerInterval.Pairs
noncomputable section


def err (K : ℕ) : ℝ := 10+8*log K

lemma control {P : Multiset ℝ} {K b : ℕ} {z : ℝ}
    (hk : 2 ≤ K) (hz : 0 < z) (hu : z ≤ 1) (he : z*K = b)
    (hp : probs P) (hr : ∀ p ∈ P, radius*p ≤ 1-p)
    (hl : (K:ℝ)-err K ≤ P.sum) (hh : P.sum ≤ K) (hs : squares P ≤ 4*err K)
    (hc : 8*amp*err K ≤ √(K:ℝ)) :
    0 < (tilted z P).sum ∧ ((tilted z P).sum-b)^2 ≤ (tilted z P).sum ∧
    squares (tilted z P)*(2/(tilted z P).sum) ≤ 16*amp^2*err K/K := by
  let D := 4*amp*err K
  have ha := amp_ge
  have ap := amp_pos
  have kp : 0 < (K:ℝ) := by positivity
  have ep : 1 ≤ err K := by
    unfold err
    linarith [log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast (by omega : 1 ≤ K))]
  have ed : err K ≤ D := by unfold D; nlinarith
  have ds : 2*D^2 ≤ K := by
    have h : 2*D ≤ √(K:ℝ) := by unfold D; linarith
    nlinarith [sq_sqrt kp.le]
  have ek : 2*err K ≤ K := by nlinarith
  obtain ⟨h₁,h₂,h₃⟩ := tilted_bounds hz hu hp hr
  have low := (mul_le_mul_of_nonneg_left hl hz.le).trans h₁
  have mid : z*K ≤ 2*(tilted z P).sum := by nlinarith
  have mp : 0 < (tilted z P).sum := by linarith [mul_pos hz kp]
  refine ⟨mp,?_,?_⟩
  · have h : |(tilted z P).sum-b| ≤ z*D := by
      rw [abs_le,← he]
      constructor
      · nlinarith
      · unfold D
        linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ amp*z),
          mul_le_mul_of_nonneg_left hh hz.le]
    have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow] at h'
    nlinarith [mul_le_mul_of_nonneg_left ds (sq_nonneg z),
      mul_le_mul_of_nonneg_right (show z^2 ≤ z by nlinarith) kp.le]
  · rw [← mul_div_assoc,div_le_div_iff₀ mp kp]
    have sp := h₃.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
    have ez : 0 ≤ err K := by linarith
    have u : z^2*K ≤ 2*(tilted z P).sum := by nlinarith
    linarith [mul_le_mul_of_nonneg_right sp kp.le,
      mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ amp^2*err K)]

def approx (K t : ℕ) : ℝ :=
  let c := K+1-t
  let z := (min K c : ℕ)/(K:ℝ)
  let G := extra (K+2) (gaps K t)
  G z * tail (z * deriv G z / G z) z c / z^c

def biasPoint (K t : ℕ) : ℝ := (min K (K+1-t) : ℕ)/(K:ℝ)

theorem relative_data {K t : ℕ} (hk : 2 ≤ K) (ht : t ≤ K)
    (hc : 8*amp*err K ≤ √(K:ℝ)) :
    (radius / √(min K (K+1-t) : ℕ) ≤
      approx K t * biasPoint K t ^ (K+1-t) / extra (K+2) (gaps K t) (biasPoint K t)) ∧
    0 < approx K t ∧
    |fraction K t / approx K t - 1| ≤ 16*amp^2*err K/(radius*√(K:ℝ)) := by
  have hn := proposals_pos K t
  let c := K+1-t
  let b := min K c
  let z := (b:ℝ)/K
  have hb : 1 ≤ b := by unfold b c; omega
  have bk : b ≤ K := min_le_left _ _
  have kp : 0 < (K:ℝ) := by positivity
  have hz : 0 < z := by unfold z; positivity
  have hu : z ≤ 1 := (div_le_one kp).mpr (by exact_mod_cast bk)
  have ez : z*K = b := div_mul_cancel₀ _ kp.ne'
  have hbc : b = c ∨ z = 1 := by
    by_cases h : c ≤ K
    · exact Or.inl (min_eq_right h)
    · right
      unfold z b
      rw [min_eq_left (le_of_not_ge h),div_self kp.ne']
  obtain ⟨P,hp,he,hy,hs,_⟩ := variance_budget hk ht hn
  obtain ⟨hl,hh⟩ := estimate hk ht hn
  have hr := separated (by omega) hn hp he
  obtain ⟨mp,md,mu⟩ := control hk hz hu ez hp hr (by unfold err; linarith) (by linarith) hs hc
  let m := (tilted z P).sum
  have bound : radius / √(K:ℝ) ≤ tail m z c :=
    (div_le_div_of_nonneg_left radius_pos.le (by positivity)
      (sqrt_le_sqrt (show (b:ℝ) ≤ K by exact_mod_cast bk))).trans
        (tail_lower (min_le_right _ _) hbc hb hz mp md)
  have rp := radius_pos
  have tp : 0 < tail m z c := lt_of_lt_of_le (by positivity) bound
  have gp := gen_pos hz hp
  have eq : extra (K+2) (gaps K t) = fun x => (pg P).eval x := by
    funext x
    have h := poly_extra (sorted K t) (greedyList_pos _ _ _) hn x
    rw [show (gaps K t).count (K+2) = t by simp [gaps,greedyList_count,greedyCount],he] at h
    exact h.symm
  have ea : approx K t = gen P z * tail m z c / z^c := by
    unfold approx
    dsimp only
    rw [eq,((pg P).hasDerivAt z).deriv,← show slope (pg P) z = m from slope_eq hz hp]
    unfold slope
    simp only [pg_eval]
    rfl
  rw [ea]
  refine ⟨?_,by positivity,?_⟩
  · change radius / √(b:ℝ) ≤ gen P z * tail m z c / z^c * z^c / extra (K+2) (gaps K t) z
    rw [div_mul_cancel₀ _ (pow_ne_zero c hz.ne'),eq]
    simp only [pg_eval,mul_div_cancel_left₀ _ gp.ne']
    exact tail_lower (min_le_right _ _) hbc hb hz mp md
  have ef := actual _ _ c _ hz hp he
  rw [show c+t = K+1 by unfold c; omega] at ef
  change fraction K t * z^c = _ at ef
  rw [div_div_eq_mul_div,ef,mul_div_mul_left _ _ gp.ne',div_sub_one tp.ne',abs_div,abs_of_pos tp]
  apply (div_le_div_of_nonneg_right ((tail_stein hz hu hp c mp).trans mu) tp.le).trans
  have ep : 0 ≤ err K := by
    unfold err
    linarith [log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast (by omega : 1 ≤ K))]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) bound).trans ?_
  apply le_of_eq
  field_simp
  ring_nf
  simp [sq_sqrt kp.le]
  ring

theorem first_relative {K t : ℕ} (hk : 2 ≤ K) (ht : t ≤ K)
    (hc : 8*amp*err K ≤ √(K:ℝ)) :
    0 < approx K t ∧
    |fraction K t / approx K t - 1| ≤ 16*amp^2*err K/(radius*√(K:ℝ)) := by
  exact (relative_data hk ht hc).2

end
end ComplementPairs.Stage.Threshold
#print axioms ComplementPairs.Stage.Threshold.relative_data
#print axioms ComplementPairs.Stage.Threshold.first_relative
