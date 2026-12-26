import Counting.Complements.MatchObservedCompare

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs

variable {α : Type}

def extend {k : ℕ} (σ : Shuffle k) (n : ℕ) : Shuffle n :=
  if h : n=k then h.symm ▸ σ else Equiv.refl _

def watch (Z : Population K t → α) (i : ℕ) (u : Population K t)
    (σ : Shuffle (matrix i u).n) : α :=
  if h : 2*i ≤ K+2 then Z (move h (extend σ) u) else Z u

lemma watch_law (Z : Population K t → α) (hi : 2*i ≤ K+2) :
    observes (statistic K ∘ (Subtype.val : Population K t → Word))
      (boundary (K+2) i ∘ Subtype.val) Z (matrix i) (watch Z i) := by
  intro H
  apply fiber_average (fun u : Population K t => (matrix i u).n)
    (fun u => H (Z u) (boundary (K+2) i u.val) (statistic K u.val))
    (fun u σ => H (watch Z i u σ) (score (matrix i u).A σ)
      (statistic K u.val - boundary (K+2) i u.val + score (matrix i u).A σ))
  intro k σ
  refine ⟨shuffleEquiv hi (extend σ),?_⟩
  intro u hu
  constructor
  · change H (Z (move hi (extend σ) u)) (boundary (K+2) i (move hi (extend σ) u).val)
      (statistic K (move hi (extend σ) u).val) = _
    rw [(scores hi (extend σ) u).1,(scores hi (extend σ) u).2,watch,dif_pos hi]
    subst k
    simp [extend]
  · change (parts i (move hi (extend σ) u)).length = k
    rw [(transition hi (extend σ) u).2,(reorder_perm _ _).length_eq]
    exact hu

variable [DecidableEq α]

def sensitivity (Z : Population K t → α) :=
  ∑ i ∈ cuts K, 𝔼 w, (matrix i w).influence (watch Z i w)

def poissonTest (m : ℝ) (f : α → ℕ → ℝ) (z : α) := ∑' k, f z k * poisson m k

theorem joint_bound (hk : 2 ≤ K) (ht : t ≤ K) (Z : Population K t → α)
    (f : α → ℕ → ℝ) (hf : ∀ z j, 0 ≤ f z j ∧ f z j ≤ 1) :
    |(𝔼 w, f (Z w) (statistic K w.val)) - 𝔼 w, poissonTest (reference K) f (Z w)| ≤
      penalty K - 27/√(reference K) + sensitivity Z * (2*(7/√(reference K))) := by
  have hm := (ref_bounds hk).1
  have hp : 0 < reference K := by linarith
  have hu : ∑ _i ∈ cuts K, (2:ℝ) = reference K := by
    have hc : (cuts K).card = K/2 := by rw [cuts,Nat.card_Icc]; omega
    rw [sum_const,hc,nsmul_eq_mul,reference,mul_comm]
  have ha (z : α) : HasSum (fun k => f z k * poisson (reference K) k)
      (poissonTest (reference K) f z) :=
    (Summable.of_nonneg_of_le (fun k => mul_nonneg (hf z k).1 (pois_pos hp k).le)
      (fun k => mul_le_of_le_one_left (pois_pos hp k).le (hf z k).2)
      (poisson_sum _).summable).hasSum
  have h := observed_compare (cuts K) (fun i => boundary (K+2) i ∘ Subtype.val)
    (statistic K ∘ Subtype.val) (SlotMatch.middle (K+2) ∘ Subtype.val) matrix (fun _ => 2)
    Z (watch Z) (fun w => second_count (valid w))
    (fun i hi => watch_law Z (by rw [cuts,mem_Icc] at hi; omega)) hm hu hf ha
  simp only [Function.comp_apply,localError,Board.loss,← expect_mul,expect_add_distrib,
    sum_add_distrib,← sum_mul] at h
  have h1 := add_le_add (overlap_sum hk (by omega : t ≤ K+1)) (crowd_sum hk ht)
  have h2 := discrepancy_sum hk ht
  have h3 := middle_mean hk (by omega : t ≤ K+1)
  have h4 := add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1
      (by positivity : 0 ≤ 2/reference K)) (mul_le_mul_of_nonneg_right h2
      (by positivity : 0 ≤ 7/√(reference K)))) (mul_le_mul_of_nonneg_right h3
      (by positivity : 0 ≤ 7/√(reference K)))
  rw [add_right_comm] at h
  refine h.trans ((add_le_add h4 le_rfl).trans (le_of_eq ?_))
  unfold penalty sensitivity
  ring
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.watch_law
#print axioms SlotMatch.Cut.joint_bound
