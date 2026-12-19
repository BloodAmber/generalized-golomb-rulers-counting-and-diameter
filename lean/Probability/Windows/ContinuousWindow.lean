import Probability.Markov.RoundedTV
import Probability.Windows.WindowLimit

noncomputable section
open Classical Finset RulerWindowTV RulerMixing Rounding Real Filter Topology RulerEntropy
namespace LMScale

lemma change_target {A : Type} [Fintype A] [DecidableEq A] {m : ℕ}
    {μ : (Fin m → A) → ℝ} (hμ : IsProb μ) (r s : ℕ) (p q : (Fin r → A) → ℝ) (i : ℕ) :
    condWindowTVToTarget r s μ q i ≤ condWindowTVToTarget r s μ p i + tv p q := by
  unfold condWindowTVToTarget
  split_ifs with h
  · let a := i-s+1
    let g := s-1
    have he : a+(g+r) ≤ m := by omega
    have ha := le_trans (Nat.le_add_right a (g+r)) he
    have hp : IsProb (prefixDist μ ha) := hμ.pushforward (prefixOf ha)
    have ht : (∑ u, prefixDist μ ha u * tv p q) = tv p q := by
      rw [← sum_mul,hp.sum_eq_one,one_mul]
    rw [← ht,← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (tv_triangle _ p q) (hp.nonneg u)
  · exact le_add_of_nonneg_right (tv_nonneg _ _)

variable {K m : ℕ}
def uniformWords (S : Finset (Fin m → Fin (K+1))) :=
  fun x => if x ∈ S then (1:ℝ)/S.card else 0

lemma words_prob {S : Finset (Fin m → Fin (K+1))} (hs : S.Nonempty) :
    IsProb (uniformWords S) := by
  have hp : (0:ℝ) < S.card := Nat.cast_pos.mpr hs.card_pos
  constructor
  · intro x; unfold uniformWords; split <;> positivity
  · unfold uniformWords
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    field_simp

def continuousError (r s : ℕ) (S : Finset (Fin m → Fin (K+1))) :=
  (∑ i ∈ Finset.range (m-r+1), condWindowTVToTarget r s (uniformWords S)
    (target K r) i) / ((m-r+1 : ℕ) : ℝ)

lemma continuous_bound (r s : ℕ) {S : Finset (Fin m → Fin (K+1))} (hs : S.Nonempty) :
    continuousError r s S ≤ windowError r s S + 6*r/((K:ℝ)+1) := by
  let N := m-r+1
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by unfold N; omega)
  have h := sum_le_sum (s:=Finset.range N) (fun i _ =>
    change_target (words_prob hs) r s (discrete K r) (target K r) i)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  refine (div_le_div_of_nonneg_right h hn.le).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ hn.ne']
  exact add_le_add le_rfl (rounded_tv K r)

lemma target_prob (K r : ℕ) : IsProb (target K r) := by
  cases r with
  | zero => exact isProb_markovPathFromDist (refChain K) (isProb_refStationary K) 0
  | succ n => exact rounded_prob K n

lemma joint_le {r : ℕ} (s : ℕ) (hr : r ≤ m)
    {S : Finset (Fin m → Fin (K+1))} (hs : S.Nonempty) :
    tv (jointRandWindow hr (uniformWords S)) (indepRandWindow m r (target K r)) ≤
      continuousError r s S :=
  tv_jointRandWindow_le_avg_condWindowTVToTarget hr (words_prob hs) (target_prob K r)

#print axioms continuous_bound
#print axioms joint_le
end LMScale
