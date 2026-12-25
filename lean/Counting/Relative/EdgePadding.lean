import Counting.Relative.FineJointCost
import Counting.Exact.FirstSpan
import Counting.Optimal.CountLayer

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology Classical
open Layers Marks LMTransfer
variable {K t m n S x : ℕ}

lemma first_lower (hm : m = K*(K+1)/2+t) :
    greedySum lmCap (K+1) t + (K+2) ≤ firstSpan (m+1) := by
  have h := (firstSpan_spec (m+1)).1
  rw [size,card_pos] at h
  obtain ⟨g,hg⟩ := h
  obtain ⟨⟨hp,hl,hv⟩,hs⟩ := mem_layer.mp hg
  have hu := greedy_lower_bound_of_segSums lmCap (K+1) (t+1) g hp hv
    (by rw [cap_lmCap_eq]; omega)
  rw [hs,greedySum,add_mul,one_mul] at hu
  unfold greedySum
  omega

theorem edge_padding (hm : m = K*(K+1)/2+t)
    (hs : greedySum lmCap (K+1) t + (K+2) ≤ S) :
    (LMScale.spacious K t).card ≤ N (m+1) S := by
  let a := S - greedySum lmCap (K+1) t
  have ha : K+2 ≤ a := by unfold a; omega
  rw [size]
  apply card_le_card_of_injOn (fun g => a::g)
  · intro g hg
    obtain ⟨hg,hr⟩ := mem_filter.mp hg
    have he := (ExactRuler.mem_good _ _ _ _).mp (List.mem_toFinset.mp hg)
    rw [cap_lmCap_eq,← hm] at he
    obtain ⟨⟨hp,hl,hv⟩,hD⟩ := he
    have hp' : ∀ y ∈ a::g, 0 < y := List.forall_mem_cons.mpr ⟨by omega,hp⟩
    refine mem_layer.mpr ⟨⟨hp',by simp [hl],fun d => ?_⟩,by rw [List.sum_cons,hD]; unfold a; omega⟩
    rw [segSums,List.count_append,single hp']
    split
    · next h =>
      have hd : a ≤ d := by
        rw [prefixSums,List.mem_cons,List.mem_map] at h
        rcases h with h|⟨z,_,h⟩ <;> omega
      specialize hr d (by omega)
      unfold lmCap
      omega
    · simpa using hv d
  · intro g _ l _ e
    exact (List.cons.inj e).2

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.first_lower
#print axioms RulerInterval.Relative.Fine.edge_padding
