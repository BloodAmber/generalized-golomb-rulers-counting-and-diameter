import Counting.Relative.JointSieve

noncomputable section
namespace RulerInterval.Relative.Joint
open Greedy LMTransfer Finset Real
open LMScale (base base_pow base_large)
variable {K m t : ℕ}

def far (K m : ℕ) := Icc (64*K+1) m
def bad (K m : ℕ) (g : List ℕ) := (far K m).filter (fun d => decide (d ≤ (segSums g).count d))
def approx (K m S : ℕ) :=
  sieve K (partialWords (64*K) m S) (bad K m) (far K m)

lemma clear (hk : 0 < K) (m S : ℕ) :
    ((partialWords (64*K) m S).filter fun g => bad K m g = ∅) = LMTransfer.layer m S := by
  ext g
  rw [mem_filter]
  constructor
  · rintro ⟨hg,he⟩
    obtain ⟨hp,hl,hv,hs⟩ := (short_words _ _ _ _).mp hg
    refine mem_layer.mpr ⟨⟨hp,hl,fun d => ?_⟩,hs⟩
    by_cases h : d ≤ 64*K
    · exact hv _ h
    have hb := short_bound hp d
    by_contra hn
    unfold lmCap at hn
    have hd : d ∈ bad K m g := mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,decide_eq_true (by omega)⟩
    simp [he] at hd
  · intro hg
    refine ⟨full_subset _ _ _ hg,eq_empty_of_forall_not_mem fun d hd => ?_⟩
    have hv := (mem_layer.mp hg).1.2.2 d
    have hh := (mem_Icc.mp (mem_filter.mp hd).1).1
    have he := of_decide_eq_true (mem_filter.mp hd).2
    unfold lmCap at hv
    omega

theorem finite (hk : 0 < K) {u : ℝ} (hu : 0 < u)
    (hb : u*(2 + 4*log ((K:ℝ)+K^3)) ≤ 1/2)
    (hm : m = K*(K+1)/2+t) (hs : m*(K+2) ≤ K^3) :
    let S := greedySum lmCap (K+1) t
    |approx K m S - (N m S:ℝ)| ≤
      ((K:ℝ)^2)^K * (price (tax K u) (K+2) * product (tax K u) (greedyList lmCap (K+1) t) /
        exp (u*((K:ℝ)^2/2))) := by
  intro S
  let A := partialWords (64*K) m S
  let F := far K m
  have hsub (g) (_ : g ∈ A) : bad K m g ⊆ F := filter_subset _ _
  have h := sieve_error K hk A (bad K m) F hsub
  unfold A at h
  rw [clear hk] at h
  rw [size]
  apply h.trans
  apply le_trans (b:=∑ _D ∈ F.powersetCard K, price (tax K u) (K+2) *
    product (tax K u) (greedyList lmCap (K+1) t) / exp (u*((K:ℝ)^2/2)))
  · refine sum_le_sum fun D hd => ?_
    obtain ⟨hD,hc⟩ := mem_powersetCard.mp hd
    have hi : ∀ {g}, g ∈ A → g ∈ tree K m ∧ g.Perm (greedyList lmCap (K+1) t) :=
      fun hg => partial_structure (by omega) hm hg
    apply simultaneous hk hu hb hc (fun d h => Nat.le_of_succ_le (mem_Icc.mp (hD h)).1) hs
    · exact fun g hg => (hi (mem_filter.mp hg).1).1
    · exact fun g hg => (hi (mem_filter.mp hg).1).2
    · unfold violates
      exact fun g hg d hd => of_decide_eq_true (mem_filter.mp ((mem_filter.mp hg).2 hd)).2
  rw [sum_const,nsmul_eq_mul,card_powersetCard]
  apply mul_le_mul_of_nonneg_right _ (div_pos (mul_pos (price_pos _ _) (product_pos _ _))
    (exp_pos _)).le
  have hmk : m ≤ K^2 := by
    apply Nat.le_of_mul_le_mul_right _ hk
    nlinarith
  have hF : F.card ≤ K^2 := by unfold F far; rw [Nat.card_Icc]; omega
  exact_mod_cast (Nat.choose_le_pow F.card K).trans (Nat.pow_le_pow_left hF K)

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.finite
