import Diameter.Linear.TripleSlots
import Diameter.Linear.LinearMoment

noncomputable section
open Classical Finset TourFiber Greedy DisjointArcs
namespace LMGraph

variable {K t : ℕ} (hK : 2 ≤ K) (b U : ℕ)
local notation "G" => graph hK t b U
def pairSet (u : ℕ) := univ.filter (fun e : (G).Arc => num e.val.1 + num e.val.2 = K+1+u)

lemma pair_size (u : ℕ) :
    (pairSet (t:=t) hK b U u).card ≤ K+2-max 1 u := by
  let S := pairSet (t:=t) hK b U u
  have hi : Set.InjOn (fun e : (G).Arc => e.val.1) S := by
    intro e he f hf h
    have h1 := (mem_filter.mp he).2
    have h2 := (mem_filter.mp hf).2
    change e.val.1 = f.val.1 at h
    rw [h] at h1
    exact Subtype.ext (Prod.ext h (Fin.ext (Nat.succ.inj (Nat.add_left_cancel (h1.trans h2.symm)))))
  rw [← card_image_of_injOn hi]
  apply num_bound _ (max 1 u) (K+2)
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  have h := (mem_filter.mp he).2
  have h1 := weight_le e.val.1
  have h2 := weight_le e.val.2
  unfold weight at h1 h2
  unfold num at *
  omega

lemma frozen (p : Maps (G).color (G).color) (e : (G).Arc)
    (h : num e.val.1 + num (p.val e).val.2 ≤ K+1+U) : p.val e = e := by
  have hc := ((G).cross e.property (p.val e).property (p.property e).symm).2
  have hn : ¬ square b U (idx b e.val.1) (idx b (p.val e).val.2) := by
    intro hs
    exact (not_lt_of_ge h) (hs.2.2 _ _ rfl rfl).2.2.2.2
  have hc' : (G).color e = Sum.inr (e.val.1,(p.val e).val.2) := by
    rw [Rectangles.color, ← hc]
    exact if_neg hn
  have aux (f : (G).Arc) (hf : (G).color f = Sum.inr (e.val.1,(p.val e).val.2)) :
      f.val = (e.val.1,(p.val e).val.2) := by
    change key b U f.val.1 f.val.2 = _ at hf
    unfold key at hf
    split at hf
    · contradiction
    · exact Sum.inr.inj hf
  exact Subtype.ext ((aux _ ((p.property e).trans hc')).trans (aux _ hc').symm)

variable (m : ℕ) [NeZero m]
local notation "N" => Rectangles.network (graph hK t b U) m

lemma short_count {u : ℕ} (hu : u ≤ U) (huK : u ≤ K) {s : (N).Experiment}
    {x : ZMod m → Vertex K t} (hr : (N).Reads x s) :
    (segSums (Network.readGaps weight x)).count (K+3+u) ≤
      K+2-max 1 u + (Match.hits (eligible hK b U u) (triple hK b U u) s.2).card := by
  have ha := read_adj hK b U m hr
  have hc := count_le_hits (weight ∘ x) (K+3+u) 3 (K+3) (fun _ => Nat.succ_pos _) ha (by omega)
  obtain ⟨e,_,hs,step⟩ := hr
  have ho (z) : (e z).val.1 = x z := hs z
  have he (z) : s.2.val (s.1.val (e z)) = e (z+1) := step z
  have hi (z) : (s.1.val (e z)).val.2 = x (z+1) := by
    rw [← ho, ← he]
    exact (s.2.property _).symm
  have fix (z) (h : num (x z) + num (x (z+1)) ≤ K+1+U) :
      s.1.val (e z) = e z ∧ (e z).val.2 = x (z+1) := by
    have hf := frozen hK b U s.1 (e z) (by rw [ho,hi]; exact h)
    exact ⟨hf,by simpa only [hf] using hi z⟩
  let H := hitStarts (weight ∘ x) (K+3+u) 3
  have hsub : H.image e ⊆ pairSet hK b U u ∪
      Match.hits (eligible hK b U u) (triple hK b U u) s.2 := by
    intro a hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    obtain ⟨n,hn,hw⟩ := (mem_filter.mp hz).2
    have h1 := weight_le (x z)
    have h2 := ha (z+1)
    unfold weight at h1 h2
    interval_cases n <;> simp only [run_head, runWeight_zero, Function.comp_apply, weight] at hw
    · omega
    · omega
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [ho,(fix z (by omega)).2]
      omega
    · have hz1 := fix z (by omega)
      have hz2 := fix (z+1) (by omega)
      have he' := he z
      rw [hz1.1] at he'
      apply mem_union_right
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [ho]; omega
      · unfold triple
        rw [he',ho,hz1.2,ho,hz2.2]
        exact ⟨rfl,by omega⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ e.injective] at hcard
  exact hc.trans (hcard.trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (pair_size hK b U u) _)))

#print axioms short_count
end LMGraph
