import Counting.Exact.FreeReflection
open Greedy ExactRuler Finset Adjacency LMScale
namespace Marks

theorem free_product {K t : ℕ} (hk : 3 ≤ K)
    (hne : 0 < (good lmCap (K+1) t).length) :
    (2*(rulers (K*(K+1)/2+t)).ncard + (bad lmCap (K+1) t).length) *
      invFact (stock lmCap (K+1) t) (K+2) =
      adjProduct (K+2) (greedyList lmCap (K+1) t) := by
  have h : minima (K*(K+1)/2+t) = ↑(classes K t) := by
    rw [← cap_lmCap_eq]
    ext a
    simp [minima, classes, mem_minimal lmCap (K+1) t hne]
  rw [all_sets,Set.ncard_image_of_injOn (no_collision _),h,Set.ncard_coe_Finset,
    ← free_count hk]
  exact exact_product lmCap (K+1) t

end Marks
#print axioms Marks.free_product
