import Counting.Relative.JointVisit
import Counting.Relative.JointState

namespace RulerInterval.Relative.Joint
open Greedy Finset LMTransfer
variable {K m t S : ℕ}

def combine (K m : ℕ) (f : Finset ℕ → ℕ) : ℤ :=
  ∑ j ∈ range (order K), ∑ D ∈ (far K m).powersetCard j, (-1:ℤ)^j * f D

theorem subfamily (hk : 0 < K) (hm : m ≤ K^2)
    {A : Finset (List ℕ)} (ha : A ⊆ partialWords (64*K) m S) (f : Finset ℕ → ℕ)
    (hf : ∀ D ⊆ far K m, f D = (intersect A (bad K m) D).card) :
    combine K m f = ((A.filter fun g => bad K m g = ∅).card:ℤ) := by
  have he : (combine K m f:ℝ) = sieve (order K) A (bad K m) (far K m) := by
    simp only [combine,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      Int.cast_natCast,sieve]
    rw [sum_sigma']
    refine sum_bij (fun u _ => u.2) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨hj,hd⟩ := mem_sigma.mp hu
      obtain ⟨hs,he⟩ := mem_powersetCard.mp hd
      exact mem_filter.mpr ⟨mem_powerset.mpr hs,he.trans_lt (mem_range.mp hj)⟩
    · rintro ⟨i,D⟩ hi ⟨j,E⟩ hj (e : D = E)
      subst E
      have he : D.card = i := (mem_powersetCard.mp (mem_sigma.mp hi).2).2
      have hg : D.card = j := (mem_powersetCard.mp (mem_sigma.mp hj).2).2
      rw [← he,← hg]
    · intro D hd
      obtain ⟨hs,hk'⟩ := mem_filter.mp hd
      exact ⟨⟨D.card,D⟩,mem_sigma.mpr ⟨mem_range.mpr hk',
        mem_powersetCard.mpr ⟨mem_powerset.mp hs,rfl⟩⟩,rfl⟩
    · intro u hu
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp (mem_sigma.mp hu).2
      simp only [hf _ hs,hc]
  have hz : ∑ D ∈ (far K m).powersetCard (order K),
      ((intersect A (bad K m) D).card : ℝ) = 0 := by
    refine sum_eq_zero fun D hd => ?_
    have hem : intersect A (bad K m) D = ∅ := by
      refine eq_empty_of_forall_not_mem fun g hg => ?_
      obtain ⟨hg',hg⟩ := mem_filter.mp hg
      have h := card_le_card hg
      rw [(mem_powersetCard.mp hd).2] at h
      exact not_le_of_gt (sparse_word hk hm (ha hg')) h
    simp [hem]
  have h := sieve_error (order K) (by unfold order; omega) A (bad K m) (far K m)
    (fun _ _ => filter_subset _ _)
  rw [hz,← he] at h
  have e := sub_eq_zero.mp (abs_nonpos_iff.mp h)
  exact_mod_cast e

theorem combine_eq (hk : 0 < K) (hm : m ≤ K^2) (f : Finset ℕ → ℕ)
    (hf : ∀ D ⊆ far K m, f D = (intersect (partialWords (64*K) m S) (bad K m) D).card) :
    combine K m f = (N m S:ℤ) := by
  rw [subfamily hk hm (Subset.refl _) f hf,clear hk,size]

def exactSpan (K m S : ℕ) := combine K m (fiber K m S)

theorem exact_span (hk : 0 < K) (hm : m ≤ K^2) :
    exactSpan K m S = (N m S:ℤ) :=
  combine_eq hk hm _ (fun _ hd => fiber_eq hd)

def exactMin (K t : ℕ) := combine K (K*(K+1)/2+t) (entry K t)

theorem exact_min (hk : 128 ≤ K) (ht : t ≤ K) :
    exactMin K t = (N (K*(K+1)/2+t) (greedySum lmCap (K+1) t):ℤ) := by
  obtain ⟨h1,h2⟩ := sizes hk ht rfl
  exact combine_eq (by omega) h2 _ (fun _ hd => entry_eq (by omega) h1 rfl h2 hd)

theorem classes_exact (hk : 128 ≤ K) (ht : t ≤ K)
    (hp : 0 < exactMin K t) :
    exactMin K t = 2*((Marks.rulers (K*(K+1)/2+t)).ncard:ℤ) := by
  rw [exact_min hk ht] at hp ⊢
  rw [greedy_count (by omega) (by exact_mod_cast hp)]
  norm_cast

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.exact_span
#print axioms RulerInterval.Relative.Joint.classes_exact
