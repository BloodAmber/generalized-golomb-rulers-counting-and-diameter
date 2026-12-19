import Counting.Exact.ShortWords
import Counting.Interval.IntervalSets

namespace LMTransfer
open Greedy ExactRuler Finset LMScale

def N (m D : ℕ) := count m m D (state m [])
def layer (m D : ℕ) := words m m D (state m [])

lemma size (m D : ℕ) : N m D = (layer m D).card := count_eq _ _ _ _

theorem mem_layer {g : List ℕ} {m D : ℕ} :
    g ∈ layer m D ↔ Valid lmCap m g ∧ g.sum = D := by
  unfold layer
  rw [mem_words (by simp) (by simp)]
  simp only [List.append_nil,legal,Marks.reversed_counts,Valid]
  tauto

theorem greedy_layer (K t : ℕ) :
    layer (K*(K+1)/2+t) (greedySum lmCap (K+1) t) =
    (good lmCap (K+1) t).toFinset := by
  ext g
  rw [mem_layer,List.mem_toFinset,mem_good,cap_lmCap_eq]

theorem greedy_count {K t : ℕ} (hk : 3 ≤ K)
    (h : 0 < N (K*(K+1)/2+t) (greedySum lmCap (K+1) t)) :
    N (K*(K+1)/2+t) (greedySum lmCap (K+1) t) =
      2*(Marks.rulers (K*(K+1)/2+t)).ncard := by
  rw [size,greedy_layer,List.toFinset_card_of_nodup (no_duplicates _ _ _)] at h ⊢
  have he : minima (K*(K+1)/2+t) = ↑(classes K t) := by
    rw [← cap_lmCap_eq]
    ext a
    simp [minima, classes, mem_minimal lmCap (K+1) t h]
  rw [Marks.all_sets,Set.ncard_image_of_injOn (Marks.no_collision _),he,
    Set.ncard_coe_Finset,free_count hk]

end LMTransfer
#print axioms LMTransfer.greedy_count
