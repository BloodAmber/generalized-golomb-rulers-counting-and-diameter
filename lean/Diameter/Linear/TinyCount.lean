import Diameter.Linear.Frozen

noncomputable section
open Classical Finset TourFiber Greedy DisjointArcs
namespace LMGraph
variable {K t : ℕ} (hK : 2 ≤ K) (ht : t ≤ K) (b U m : ℕ) [NeZero m]
local notation "G" => graph hK t b U
local notation "N" => Rectangles.network (graph hK t b U) m

include ht in
lemma tiny_count {s : (N).Experiment} {x : ZMod m → Vertex K t} (hr : (N).Reads x s)
    (d : ℕ) (hd : 0 < d) (hd' : d ≤ K+2) :
    (segSums (Network.readGaps weight x)).count d < min d (K+1) := by
  have ha := read_adj hK b U m hr
  have hc := count_le_hits (weight ∘ x) d 1 (K+3) (fun _ => Nat.succ_pos _) ha (by omega)
  let H := hitStarts (weight ∘ x) d 1
  have hw (z : ZMod m) (hz : z ∈ H) : weight (x z) = d := by
    obtain ⟨n,hn,he⟩ := (mem_filter.mp hz).2
    interval_cases n <;> simp [run_head, runWeight_zero] at he
    · omega
    · exact he
  rcases H.eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact lt_of_le_of_lt hc (by change H.card < min d (K+1); rw [h,card_empty]; omega)
  obtain ⟨e,_,hs,_⟩ := hr
  have hsub : H.image e ⊆ univ.filter (fun a : (G).Arc => a.val.1 = x i) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _, (hs z).trans (weigh_inj ((hw z hz).trans (hw i hi).symm))⟩
  have h := card_le_card hsub
  rw [card_image_of_injective _ e.injective, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, out_degree hK ht] at h
  refine lt_of_le_of_lt (hc.trans h) ?_
  have h0 := hw i hi
  unfold weight at h0
  split <;> omega

#print axioms tiny_count
end LMGraph
