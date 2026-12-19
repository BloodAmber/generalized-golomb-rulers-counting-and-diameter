import Counting.Exact.ShortSpan
namespace LMTransfer
open Finset Greedy ExactRuler LMScale Marks

def fixed (m D : ℕ) := ∑ g ∈ layer m D, if g.reverse = g then 1 else 0

theorem orbit_size (m D : ℕ) :
    N m D + fixed m D = 2*((layer m D).image unoriented).card := by
  let S := layer m D
  let w (g : List ℕ) : ℕ := 1 + if g.reverse = g then 1 else 0
  have ht : N m D + fixed m D = ∑ g ∈ S, w g := by
    simp [S,w,sum_add_distrib,size,fixed]
  rw [ht,← sum_fiberwise_of_maps_to (g:=unoriented) (t:=S.image unoriented)
    (fun g hg => mem_image_of_mem _ hg)]
  have hw (a) (ha : a ∈ S.image unoriented) :
      (∑ g ∈ S with unoriented g = a, w g) = 2 := by
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨hp,hn,hs⟩,he⟩ := mem_layer.mp hg
    have hr : g.reverse ∈ S := mem_layer.mpr
      ⟨⟨fun d hd => hp d (List.mem_reverse.mp hd),by simpa using hn,
        fun d => (reversed_counts g d).trans_le (hs d)⟩,by simpa using he⟩
    have heq : S.filter (fun u => unoriented u = unoriented g) = unoriented g := by
      ext u
      rw [mem_filter,orientation_iff]
      simp only [unoriented,mem_insert,mem_singleton]
      exact ⟨And.right,fun h => ⟨by rcases h with rfl|rfl; exact hg; exact hr,h⟩⟩
    rw [heq]
    by_cases h : g.reverse = g
    · simp [unoriented,w,h]
    · simp [unoriented,w,h,Ne.symm h]
  rw [sum_congr rfl hw]
  simp [S,mul_comm]

theorem optimal_count {m D : ℕ} (h : 0 < N m D) (hl : ∀ d < D, N m d = 0) :
    N m D + fixed m D = 2*(rulers m).ncard := by
  rw [size] at h
  obtain ⟨w,hw⟩ := card_pos.mp h
  obtain ⟨hv,he⟩ := mem_layer.mp hw
  have lb (g : List ℕ) (hg : Valid lmCap m g) : D ≤ g.sum := by
    by_contra! hh
    have ht := hl _ hh
    rw [size,card_eq_zero] at ht
    have hmem : g ∈ layer m g.sum := mem_layer.mpr ⟨hg,rfl⟩
    simp [ht] at hmem
  have hm : minima m = ↑((layer m D).image unoriented) := by
    have hs : {g | Minimal lmCap m g} = ↑(layer m D) := by
      ext g
      simp only [Set.mem_setOf_eq,mem_coe,mem_layer,ExactRuler.Minimal]
      exact ⟨fun H => ⟨H.1,le_antisymm ((H.2 w hv).trans_eq he) (lb _ H.1)⟩,
        fun H => ⟨H.1,fun a ha => H.2.trans_le (lb a ha)⟩⟩
    rw [minima,hs,coe_image]
  rw [all_sets,Set.ncard_image_of_injOn (no_collision _),hm,Set.ncard_coe_Finset]
  exact orbit_size m D

end LMTransfer
#print axioms LMTransfer.optimal_count
