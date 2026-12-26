import Counting.Complements.MatchThirdHalf

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


open Filter Topology

def passBoth (K t : ℕ) :=
  𝔼 w : Population K t, jump (K+3) (third w) * jump (K+2) (statistic K w.val)

def survivingThree (K t : ℕ) :=
  (passing (K+4) (K+3) (passing (K+3) (K+2) (screened K t))).length

def estimateThree (K t : ℕ) : ℝ :=
  ((adjProduct (K+2) (gaps K t) / multiplicityFact (gaps K t) : ℕ) : ℝ) *
    approx K t / 4

theorem pass_both_limit (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K => passBoth K (t K)) atTop (𝓝 (1/4)) := by
  have h := (third_pass_limit t ht).add ((third_limit t ht).mul_const (1/2))
  rw [show (0:ℝ)+1/2*(1/2)=1/4 by norm_num] at h
  simpa only [passBoth,thirdPass,sub_add_cancel] using h

lemma pass_both_ratio (K t : ℕ) :
    passBoth K t = (survivingThree K t:ℝ) / (screened K t).length := by
  let f : WordTest := fun w =>
    jump (K+3) ((segSums w).count (K+4)) * jump (K+2) ((segSums w).count (K+3))
  have e (L : List (List ℕ)) : (L.map f).sum =
      ((passing (K+4) (K+3) (passing (K+3) (K+2) L)).length:ℝ) := by
    induction L with
    | nil => simp [passing]
    | cons w L ih =>
      unfold passing at *
      rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
      by_cases h : (segSums w).count (K+3) ≤ K+2 <;>
        by_cases g : (segSums w).count (K+4) ≤ K+3 <;>
        simp [f,jump,h,g,add_comm]
  change (𝔼 w : Population K t, f w.val) = _
  rw [population_avg f,avg,e]
  rfl

lemma three_ratio (hk : 2 ≤ K) (ht : t ≤ K) :
    (survivingThree K t : ℝ)/estimateThree K t =
      (fraction K t / approx K t) * (4 * passBoth K t) := by
  obtain ⟨u⟩ := inhabited_screen (by omega : 0 < K) (by omega : t ≤ K+1)
  have hn : 0 < (screened K t).length := List.length_pos_of_mem (List.mem_toFinset.mp u.property)
  have h : (0:ℝ) < (screened K t).length := by positivity
  rw [estimateThree,← unlabelled_count_eq_adjProduct_div _ (sorted K t),pass_both_ratio]
  change _ = (((screened K t).length:ℝ) / (validWords (K+2) (gaps K t)).length /
    approx K t) * _
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  have hc := mul_inv_cancel₀ h.ne'
  linear_combination -4 * (survivingThree K t:ℝ) *
    ((validWords (K+2) (gaps K t)).length:ℝ)⁻¹ * (approx K t)⁻¹ * hc

theorem three_relative (t : ℕ → ℕ) (ht : ∀ᶠ K in atTop, t K ≤ K) :
    Tendsto (fun K => (survivingThree K (t K):ℝ)/estimateThree K (t K)) atTop (𝓝 1) := by
  have h := (first_limit t ht).mul ((pass_both_limit t ht).const_mul 4)
  rw [show (1:ℝ)*(4*(1/4))=1 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2,ht] with K hk hu
  exact (three_ratio hk hu).symm

theorem product_rate (hk : 6 ≤ K) (ht : t ≤ K)
    (f : History K × ℕ → ℕ → ℝ) (hf : ∀ z j, 0 ≤ f z j ∧ f z j ≤ 1) :
    |(𝔼 w : Population K t, f (history w, third w) (statistic K w.val)) -
      𝔼 w : Population K t, poissonTest (reference K)
        (fun h u => poissonTest (reference K) f (h,u)) (history w)| ≤
        (22898+356*exp 2)*(err K/√(K:ℝ)) := by
  refine (product_bound (by omega : 2 ≤ K) ht f hf).trans
    ((add_le_add le_rfl (marginal_rate hk ht)).trans ?_)
  unfold marginalRate thirdError
  exact le_of_eq (by ring)

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.pass_both_limit
#print axioms SlotMatch.Cut.pass_both_ratio
#print axioms SlotMatch.Cut.three_relative
#print axioms SlotMatch.Cut.product_rate
