import Diameter.Superlinear.ShortReduction
import Probability.Concentration.WindowTail

open Classical ExactRuler Filter RulerScaling Adjacency Finset Real Greedy
namespace Superlinear
noncomputable section

theorem short_concentration {f : ℕ → ℕ} {p c : ℝ} (hc : 0 < c) :
    shortDistance f p c := by
  intro e he _
  let η := (e/2)/(1+e)
  have hη : 0 < η := by unfold η; positivity
  let D := (1+η)*log (1+η)-η
  have hD : 0 < D := lt_of_lt_of_le (by positivity)
    (RulerConcentration.kl_rate_ge_quadratic hη.le)
  refine ⟨D*((1+e)*c)/2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro v _ m b W q d hd _
  let V := (1+e)*W
  have hv : 0 < V := by unfold V W; positivity
  have heq : D*((1+e)*c)/2*(n:ℝ)^p = D*V/2 := by unfold V W; ring
  rw [heq]
  have hb (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ n+1) : 0 ≤ b i := by unfold b; positivity
  have r := q.regular hb
  refine WordMass.window_tail r (d-(n+2)) hv hη (q.basic hb hv.le _)
    _ ((nodup_validWords _ _).filter _) ?_ ?_
  · intro g hg
    exact ((mem_validWords_iff _ (inventoryList_sorted _ _) _).mp (List.mem_filter.mp hg).1).1
  · intro g hg
    have h := of_decide_eq_true (List.mem_filter.mp hg).2
    have hηv : η*V = e/2*W := by
      unfold V η
      rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    rw [hηv,show n+1+1+(d-(n+2)) = d by omega]
    exact h

theorem strong_probability {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) : ∃ a, 0 < a ∧ strongRare f p a :=
  rare_of_short hp hc hf (short_concentration hc)

theorem all_sizes {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) :
    ∀ᶠ m : ℕ in atTop, ∃ K t, m = cap f K+t ∧ t < f (K+1) ∧
      ∃ g, Minimal f m g ∧ g.sum = greedySum f K t := by
  obtain ⟨a,ha,hr⟩ := strong_probability hp hc hf
  exact all_sizes_of_rare hp hc hf ha (rare_of_strong ha hr)

theorem enumeration {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      let W := candidates f n (f (n+1))
      let E := good f (n+1) 0
      0 < E.length ∧ (∀ g, g ∈ E ↔ Minimal f (cap f (n+1)) g) ∧
      W.length * invFact f (n+1) = adjProduct (n+2) (greedyList f (n+1) 0) ∧
      1 - (E.length:ℝ)/W.length ∈ Set.Icc 0 (exp (-(a*(n:ℝ)^p))) := by
  obtain ⟨a,ha,hr⟩ := strong_probability hp hc hf
  exact ⟨a/2,by positivity,enumeration_of_strong hp hc hf ha hr⟩

end
end Superlinear
#print axioms Superlinear.short_concentration
#print axioms Superlinear.strong_probability
#print axioms Superlinear.all_sizes
#print axioms Superlinear.enumeration
