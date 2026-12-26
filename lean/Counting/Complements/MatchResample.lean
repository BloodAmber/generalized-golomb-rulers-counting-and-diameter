import Counting.Complements.MatchFiber
import Counting.Complements.MatchEncode

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section
open Adjacency Greedy ComplementPairs.Stage.Threshold
namespace Cut
variable {T i a b : ℕ} {A w : Word} {C : List Word}

variable {K t : ℕ}

lemma inhabited_screen (hk : 0 < K) (ht : t ≤ K+1) : Nonempty (Population K t) := by
  have hn := proposals_pos K t
  have h := poly_extra (sorted K t) (greedyList_pos _ _ _) hn 0
  have hc : (gaps K t).count (K+2) = t := by simp [gaps,greedyList_count,greedyCount]
  rw [hc,← Polynomial.coeff_zero_eq_eval_zero] at h
  have he := (Real.exp_pos _).trans_le (void_bound hk hn)
  rw [← h] at he
  have hp := he.trans_le (coeff_pass _ _ _ (K+1) (by omega) _)
  by_contra hall
  have e : screened K t = [] := by
    cases hh : screened K t with
    | nil => rfl
    | cons a L => exact (hall ⟨⟨a,by simp [hh]⟩⟩).elim
  unfold screened at e
  simp [e] at hp

theorem resampling (hi : 2*i ≤ K+2) :
    resamples (statistic K ∘ (Subtype.val : Population K t → Word))
      (boundary (K+2) i ∘ Subtype.val) (matrix i) := by
  intro H
  apply fiber_average (fun u : Population K t => (matrix i u).n)
    (fun u => H (boundary (K+2) i u.val) (statistic K u.val))
    (fun u σ => H (score (matrix i u).A σ)
      (statistic K u.val - boundary (K+2) i u.val + score (matrix i u).A σ))
  intro k σ
  let p : ∀ n, Shuffle n := fun n => if h : n=k then h.symm ▸ σ else Equiv.refl _
  refine ⟨shuffleEquiv hi p,?_⟩
  intro u hu
  constructor
  · change H (boundary (K+2) i (move hi p u).val) (statistic K (move hi p u).val) = _
    rw [(scores hi p u).1,(scores hi p u).2,show p (matrix i u).n = hu.symm ▸ σ from
      dif_pos hu]
  · change (parts i (move hi p u)).length = k
    rw [(transition hi p u).2,(reorder_perm _ p).length_eq]
    exact hu

theorem second_screen (hk : 2 ≤ K) (ht : t ≤ K+1) :
    |(𝔼 u : Population K t, if statistic K u.val ≤ K+2 then (1:ℝ) else 0) -
       ∑ j ∈ range (K+3), RulerInterval.Pairs.poisson (reference K) j| ≤
      (∑ i ∈ cuts K, 𝔼 u : Population K t, localError (matrix i u) 2 (reference K)) +
      (𝔼 u : Population K t, (middle (K+2) u.val : ℝ)) * (7/Real.sqrt (reference K)) := by
  letI := inhabited_screen (by omega : 0 < K) ht
  apply second_if_resampled (t:=t) hk Subtype.val valid matrix
  intro i hi
  rw [cuts,mem_Icc] at hi
  exact resampling (by omega)
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.inhabited_screen
#print axioms SlotMatch.Cut.resampling
#print axioms SlotMatch.Cut.second_screen
