import Diameter.Superlinear.ExactReduction

noncomputable section
open Classical Greedy ExactRuler Filter Real
namespace Superlinear

lemma total_diverges {f : ℕ → ℕ} {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) : Tendsto (cap f) atTop atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (full_usable hp hc hf)
  have h (k : ℕ) : k ≤ cap f (N+k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hpos := (hN (N+k) (by omega)).1
      rw [← Nat.add_assoc,show cap f (N+k+1) = cap f (N+k)+f (N+k+1) from rfl]
      omega
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (N+b)] with x hx
  have hh := h (x-N)
  rw [Nat.add_sub_of_le (by omega : N ≤ x)] at hh
  omega

theorem all_sizes_of_rare {f : ℕ → ℕ} {p c a : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hf : Growth f p c) (ha : 0 < a) (hr : rare f p a) :
    ∀ᶠ m : ℕ in atTop, ∃ K t, m = cap f K+t ∧ t < f (K+1) ∧
      ∃ g, Minimal f m g ∧ g.sum = greedySum f K t := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (attainment_of_rare hp hc hf ha hr)
  filter_upwards [eventually_ge_atTop (cap f N)] with m hm
  have hex : ∃ k, m < cap f (N+k+1) := by
    obtain ⟨L,hL⟩ := eventually_atTop.1 ((total_diverges hp hc hf).eventually
      (eventually_gt_atTop m))
    exact ⟨L,hL _ (by omega)⟩
  let j := Nat.find hex
  let K := N+j
  have hu : m < cap f K+f (K+1) := Nat.find_spec hex
  have hl : cap f K ≤ m := by
    unfold K
    by_cases hz : j=0
    · simpa [hz] using hm
    have hlt : j-1 < Nat.find hex := by change j-1<j; omega
    have h' := Nat.find_min hex hlt
    rw [show N+(j-1)+1 = N+j by omega] at h'
    exact le_of_not_gt h'
  have he : m = cap f K+(m-cap f K) := by omega
  have ht : m-cap f K < f (K+1) := by omega
  refine ⟨K,m-cap f K,he,ht,?_⟩
  obtain ⟨g,hg,hs⟩ := hN K (Nat.le_add_right _ _) _ ht.le
  exact ⟨g,by rwa [← he] at hg,hs⟩

#print axioms all_sizes_of_rare
end Superlinear
