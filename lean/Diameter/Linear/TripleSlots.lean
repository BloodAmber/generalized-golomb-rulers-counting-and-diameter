import Diameter.Linear.LowerRange
import Probability.Paths.MatchPowers

noncomputable section
open Classical Finset TourFiber
namespace LMGraph
variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U : ℕ)
local notation "G" => graph hK t b U

def incoming (e : (G).Arc) := e.val.2
def outgoing (e : (G).Arc) := e.val.1

def eligible (u : ℕ) : Finset (G).Arc :=
  univ.filter fun e => num e.val.1 < u
def ordinary (u : ℕ) : Finset (G).Arc :=
  (eligible hK b U u).filter fun e => num e.val.2 ≤ K

def triple (u : ℕ) (e f : (G).Arc) : Prop :=
  e.val.2 = f.val.1 ∧ num e.val.1 + num e.val.2 + num f.val.2 = K+u

lemma triple_unique (u : ℕ) (e f g : (G).Arc)
    (hf : triple hK b U u e f) (hg : triple hK b U u e g) : f = g := by
  refine Subtype.ext (Prod.ext (hf.1.symm.trans hg.1) (Fin.ext ?_))
  exact Nat.succ.inj (Nat.add_left_cancel (hf.2.trans hg.2.symm))

include ht in
lemma fiber_size (e : (G).Arc) :
    (Match.fiber (incoming hK b U) e).card = count e.val.2 := by
  have h := in_degree hK ht b U e.val.2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  refine Eq.trans (congrArg Finset.card ?_) h
  ext x
  simp [Match.fiber, incoming, eq_comm]

lemma small_fiber (u : ℕ) (i : Vertex K t) :
    ((eligible hK b U u).filter fun e => e.val.2 = i).card ≤ (smallPrior i u).card := by
  refine card_le_card_of_injOn (fun e => e.val.1) ?_ ?_
  · intro e he
    obtain ⟨h1,h2⟩ := mem_filter.mp he
    subst i
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e.property⟩,(mem_filter.mp h1).2⟩
  · intro e he f hf h
    exact Subtype.ext (Prod.ext h ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))

include ht in
lemma triple_mean {u : ℕ} (hu : u ≤ K) (hu1 : 1 ≤ u) :
    Match.mean (eligible (t:=t) hK b U u) (incoming hK b U) ≤ u := by
  unfold Match.mean
  rw [← sum_fiberwise_of_maps_to (g:=fun e : (G).Arc => e.val.2) (fun e _ => mem_univ _)]
  refine le_trans ?_ (triple_sum hK ht hu hu1)
  apply sum_le_sum
  intro i _
  let S := (eligible hK b U u).filter fun e : (G).Arc => e.val.2 = i
  calc
    _ = ∑ _e ∈ S, (1:ℝ) / count i := by
      refine sum_congr rfl fun e he => ?_
      rw [fiber_size hK ht b U e, (mem_filter.mp he).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_one_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (small_fiber hK b U u i)) (by positivity)

#print axioms triple_mean

include ht in
lemma eligible_size {u : ℕ} (hu : u ≤ K) :
    (eligible (t:=t) hK b U u).card ≤ u^2 := by
  let S := univ.filter fun v : Vertex K t => num v < u
  have hS : S.card ≤ u := (num_bound S 0 u fun _ h =>
    ⟨Nat.zero_le _,(mem_filter.mp h).2⟩).trans (Nat.sub_le _ _)
  have hsum := sum_fiberwise_of_maps_to (s:=eligible hK b U u) (t:=S)
    (g:=fun e : (G).Arc => e.val.1) (fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hsum
  rw [← hsum]
  calc
    _ ≤ ∑ _v ∈ S, u := by
      apply sum_le_sum
      intro v hv
      have hc : num v < u := (mem_filter.mp hv).2
      refine le_trans (card_le_card (filter_subset_filter (fun a : (G).Arc => a.val.1 = v)
        (subset_univ _))) ?_
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, out_degree hK ht,
        if_pos (by omega)]
      exact hc.le
    _ ≤ u^2 := by simpa [sq] using Nat.mul_le_mul_right u hS

lemma few_predecessors (u : ℕ) (i : Vertex K t) :
    (smallPrior i u).card ≤ u-1 :=
  num_bound _ 1 u (fun _ h => ⟨Nat.succ_pos _,(mem_filter.mp h).2⟩)

include ht in
lemma ordinary_room {u : ℕ} (hu : 4*u ≤ K) (e : (G).Arc)
    (he : e ∈ ordinary hK b U u) :
    (K : ℝ)/2 ≤ ((Match.fiber (incoming hK b U) e \ ordinary hK b U u).card : ℝ) := by
  let F := Match.fiber (incoming hK b U) e
  let A := ordinary (t:=t) hK b U u
  have hsub : F ∩ A ⊆ (eligible hK b U u).filter fun x => x.val.2 = e.val.2 := by
    intro x hx
    obtain ⟨h1,h2⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp h2).1,(mem_filter.mp h1).2.symm⟩
  have h1 := (card_le_card hsub).trans ((small_fiber hK b U u _).trans (few_predecessors _ _))
  have h2 : F.card = num e.val.2 := (fiber_size hK ht b U e).trans
    (if_pos (mem_filter.mp he).2)
  have h3 := card_sdiff_add_card_inter F A
  have h4 : num e.val.1 < u := (mem_filter.mp (mem_filter.mp he).1).2
  have h5 := edge_lb (show edge e.val.1 e.val.2 from e.property)
  unfold weight at h5
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast (show K ≤ (F \ A).card * 2 by omega)

lemma extra_size (u : ℕ) :
    (eligible (t:=t) hK b U u \ ordinary hK b U u).card ≤ u-1 := by
  let S := eligible (t:=t) hK b U u \ ordinary hK b U u
  have sub : S.image (fun e => e.val.1) ⊆ univ.filter (fun v => num v < u) := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_sdiff.mp he).1).2⟩
  have hx (e : (G).Arc) (he : e ∈ S) : num e.val.2 = K+1 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp he
    have h3 : ¬num e.val.2 ≤ K := fun h => h2 (mem_filter.mpr ⟨h1,h⟩)
    have h4 := weight_le e.val.2
    unfold weight at h4
    omega
  have hi : Set.InjOn (fun e : (G).Arc => e.val.1) S := by
    intro x h y g hxy
    exact Subtype.ext (Prod.ext hxy (Fin.ext (Nat.succ.inj ((hx x h).trans (hx y g).symm))))
  have h := card_le_card sub
  rw [card_image_of_injOn hi] at h
  exact h.trans (num_bound _ 1 u (fun _ hv => ⟨Nat.succ_pos _,(mem_filter.mp hv).2⟩))

#print axioms ordinary_room
#print axioms eligible_size
#print axioms extra_size
end LMGraph
