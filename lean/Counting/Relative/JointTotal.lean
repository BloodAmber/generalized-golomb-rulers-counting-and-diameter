import Counting.Relative.JointWalk

namespace RulerInterval.Relative.Joint
open Greedy Finset Real Filter Topology
variable {K m t : ℕ}

def total (K t : ℕ) : ℤ :=
  let m := K*(K+1)/2+t
  ∑ j ∈ range K, ∑ D ∈ (far K m).powersetCard j, (-1:ℤ)^j * entry K t D

lemma sizes (hk : 128 ≤ K) (ht : t ≤ K) (hm : m = K*(K+1)/2+t) :
    64*K ≤ m ∧ m ≤ K^2 := by
  have := Nat.mul_le_mul_right K hk
  rw [hm]
  constructor
  · have : 2*(64*K) ≤ K*(K+1) := by nlinarith
    omega
  · have : K*(K+1)+2*t ≤ 2*K^2 := by nlinarith
    omega

theorem total_eq (hk : 128 ≤ K) (ht : t ≤ K) :
    (total K t:ℝ) = approx K (K*(K+1)/2+t) (greedySum lmCap (K+1) t) := by
  let m := K*(K+1)/2+t
  obtain ⟨h1,h2⟩ := sizes hk ht (show m = _ from rfl)
  simp only [total,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,approx,sieve]
  rw [sum_sigma']
  refine sum_bij (fun u _ => u.2) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hj,hd⟩ := mem_sigma.mp hu
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hd
    exact mem_filter.mpr ⟨mem_powerset.mpr hs,he.trans_lt (mem_range.mp hj)⟩
  · rintro ⟨i,D⟩ hi ⟨j,E⟩ hj (e : D = E)
    subst E
    have he : D.card = i := (mem_powersetCard.mp (mem_sigma.mp hi).2).2
    have hf : D.card = j := (mem_powersetCard.mp (mem_sigma.mp hj).2).2
    rw [← he,← hf]
  · intro D hd
    obtain ⟨hs,hk'⟩ := mem_filter.mp hd
    exact ⟨⟨D.card,D⟩,mem_sigma.mpr ⟨mem_range.mpr hk',
      mem_powersetCard.mpr ⟨mem_powerset.mp hs,rfl⟩⟩,rfl⟩
  · intro u hu
    obtain ⟨hs,he⟩ := mem_powersetCard.mp (mem_sigma.mp hu).2
    simp only [entry_eq (by omega : 0 < K) h1 (show m = K*(K+1)/2+t from rfl) h2 hs,he]
    rfl

theorem total_limit (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K : ℕ => (total K (t K):ℝ) /
      (2*(Marks.rulers (K*(K+1)/2+t K)).ncard)) atTop (𝓝 1) := by
  apply (ratio_limit t ht).congr'
  filter_upwards [eventually_ge_atTop 128,ht] with K hk ht'
  rw [total_eq hk ht']

theorem counters (K : ℕ) (D : Finset ℕ) (hd : D.card < K) :
    (tracked K D).card ≤ 65*K := by
  apply (card_union_le _ _).trans
  rw [Nat.card_Icc]
  omega

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.total_limit
#print axioms RulerInterval.Relative.Joint.counters
