import Counting.LowerBounds.BlendFinite

noncomputable section
namespace RulerInterval.Shannon
open Finset Real
variable {D : Finset ℕ} {P : ℕ → ℕ → ℝ} {d : ℕ → ℝ} {m : ℕ}

def info (p : ℝ) := -(p * log p)

lemma product (p q : ℝ) : info (p*q) = info p*q + p*info q := by
  by_cases hp : p = 0
  · simp [hp,info]
  by_cases hq : q = 0
  · simp [hq,info]
  unfold info
  rw [log_mul hp hq]
  ring

lemma point {p N : ℝ} (hp : 0 ≤ p) (hN : 1 ≤ N) :
    info p ≤ p * log N + 1/N - p := by
  have hn : 0 < N := by linarith
  rcases hp.eq_or_lt with h|h
  · rw [← h]; simp [info,hn.le]
  have ht := log_le_sub_one_of_pos (by positivity : 0 < 1/(N*p))
  rw [log_div one_ne_zero (by positivity),log_one,log_mul hn.ne' h.ne'] at ht
  have he : p*(1/(N*p)) = 1/N := by field_simp; ring
  unfold info
  linarith [mul_le_mul_of_nonneg_left ht h.le]

lemma group {α : Type} (S : Finset α) (p : α → ℝ) {N : ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) (hN : 1 ≤ N) (hs : (S.card:ℝ) ≤ N) :
    (∑ i ∈ S, info (p i)) ≤ (∑ i ∈ S, p i)*log N + 1 - ∑ i ∈ S, p i := by
  have ht := sum_le_sum (s:=S) (fun i hi => point (hp i hi) hN)
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,mul_one_div] at ht
  linarith [(div_le_one (by linarith : 0 < N)).mpr hs]

lemma retained {α : Type} [DecidableEq α] {S G : Finset α} {p : α → ℝ} {N T ε : ℝ}
    (hp : ∀ i ∈ S, 0 ≤ p i) (hm : (∑ i ∈ S, p i) = 1)
    (hG : G ⊆ S) (hg : 1-ε ≤ ∑ i ∈ G, p i)
    (hn : 1 ≤ N) (ht : 1 ≤ T) (hc : (G.card:ℝ) ≤ N) (hs : (S.card:ℝ) ≤ T) :
    (∑ i ∈ S, info (p i)) ≤ log N + 1 + ε*log T := by
  have hb : S \ G ⊆ S := sdiff_subset
  have h1 := group G p (fun i hi => hp i (hG hi)) hn hc
  have h2 := group (S \ G) p (fun i hi => hp i (hb hi)) ht
    ((Nat.cast_le.mpr (card_le_card hb)).trans hs)
  have h3 : (∑ i ∈ S \ G, p i) + ∑ i ∈ G, p i = 1 := (sum_sdiff hG).trans hm
  have h4 : 0 ≤ ∑ i ∈ S \ G, p i := sum_nonneg fun i hi => hp i (hb hi)
  rw [← sum_sdiff hG]
  linarith [mul_le_mul_of_nonneg_right (by linarith : (∑ i ∈ S \ G, p i) ≤ ε) (log_nonneg ht),
    mul_le_mul_of_nonneg_right (by linarith : (∑ i ∈ G, p i) ≤ 1) (log_nonneg hn)]

end RulerInterval.Shannon
#print axioms RulerInterval.Shannon.retained
