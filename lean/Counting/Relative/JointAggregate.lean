import Counting.Relative.JointSpace

namespace RulerInterval.Relative.Joint
open Finset
variable {K m b t : ℕ}

def radix (K : ℕ) := 64*K+K^2+10

lemma aggregate (hm : m ≤ K^2) (f : Finset ℕ → ℕ) (C E : ℕ)
    (hf : ∀ D, f D ≤ C * radix K^(E+D.card)) :
    (∑ j ∈ range (order K), ∑ D ∈ (far K m).powersetCard j, f D) ≤
      order K * C * radix K^(order K + (E+order K)) := by
  have ha : 1 ≤ radix K := by unfold radix; omega
  have hs : (far K m).card ≤ radix K := by unfold far radix; rw [Nat.card_Icc]; omega
  trans ∑ _j ∈ range (order K), (radix K)^(order K) * (C * radix K^(E+order K))
  · refine sum_le_sum fun j hj => ?_
    have he := (mem_range.mp hj).le
    trans ∑ _D ∈ (far K m).powersetCard j, C * radix K^(E+order K)
    · refine sum_le_sum fun D hd => (hf D).trans (Nat.mul_le_mul_left C ?_)
      exact Nat.pow_le_pow_right ha (Nat.add_le_add_left ((mem_powersetCard.mp hd).2.le.trans he) _)
    rw [sum_const,smul_eq_mul,card_powersetCard]
    exact Nat.mul_le_mul_right _ ((Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right ha he)))
  rw [sum_const,card_range,smul_eq_mul,pow_add (radix K) (order K)]
  exact le_of_eq (by ring)

theorem span_states (hm : m ≤ K^2) (hb : 0 < b) (hu : b ≤ 64*K) :
    let w := capSize K m b
    (∑ j ∈ range (order K), ∑ D ∈ (far K m).powersetCard j, Nat.card (Live K m D)) ≤
      order K * (w+1) * radix K^(order K + (w+64*K+1+order K)) := by
  intro w
  refine aggregate hm _ _ _ fun D => (live_bound hb hu).trans ?_
  rw [show w+64*K+1+D.card = w+(64*K+1+D.card) by omega,pow_add (radix K) w,← mul_assoc]
  have he : 64*K+m+1 ≤ radix K := by unfold radix; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))
    (Nat.pow_le_pow_left (show m+1 ≤ radix K by omega) _)

theorem optimal_states (hk : 128 ≤ K) (ht : t ≤ K) :
    let m := K*(K+1)/2+t
    (∑ j ∈ range (order K), ∑ D ∈ (far K m).powersetCard j, Nat.card (State K t D)) ≤
      order K * 1 * radix K^(order K + (67*K+1+order K)) := by
  intro m
  have hm : m ≤ K^2 := (sizes hk ht rfl).2
  refine aggregate hm _ _ _ fun D => (state_bound ht D).trans ?_
  have he : (tracked K D).card ≤ 64*K + D.card := by
    apply (card_union_le _ _).trans
    rw [Nat.card_Icc]; omega
  have hb : K+3 ≤ radix K := by unfold radix; omega
  have hc : m+1 ≤ radix K := by unfold radix; omega
  rw [one_mul,show 67*K+1+D.card = (K+1+2*K)+(64*K+D.card) by omega,
    pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_left hb _)) ((Nat.pow_le_pow_left hc _).trans
      (Nat.pow_le_pow_right (by omega) he))

theorem cap_bound {a : ℕ} (hk : K ≤ a^3) (ha : 0 < a) (hm : m ≤ K^2) :
    capSize K m (a^2) ≤ 68*a^4 := by
  have h1 : 1 ≤ a := ha
  have h2 : m ≤ a^6 := hm.trans ((Nat.pow_le_pow_left hk 2).trans_eq (by ring))
  have h3 : K ≤ a^6 := hk.trans (Nat.pow_le_pow_right h1 (by decide))
  rw [capSize]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < a^2)
  apply (Nat.div_mul_le_self _ _).trans
  nlinarith [Nat.pow_le_pow_right h1 (by decide : 2 ≤ 6),one_le_pow₀ (n:=6) h1]

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.span_states
#print axioms RulerInterval.Relative.Joint.optimal_states
#print axioms RulerInterval.Relative.Joint.cap_bound
