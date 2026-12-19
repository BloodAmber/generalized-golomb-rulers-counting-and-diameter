import Counting.Relative.MirrorCross

namespace RulerInterval.Relative
open Greedy Finset LMTransfer Marks
variable {m S H K : ℕ} {g : List ℕ}

def shortPal (h m S : ℕ) := (partialWords h m S).filter fun g => g.reverse = g

def excessLeft (H m S : ℕ) :=
  (shortPal (8*H) m S \ pal m S).image fun g => g.take (m/2)

lemma included_pal (h m S : ℕ) : pal m S ⊆ shortPal h m S :=
  filter_subset_filter _ (full_subset _ _ _)

lemma excess_card (H m S : ℕ) :
    (excessLeft H m S).card = (shortPal (8*H) m S).card - (pal m S).card := by
  rw [← card_sdiff (included_pal _ _ _)]
  apply card_image_of_injOn
  intro g hg l hl he
  obtain ⟨hw,hr⟩ := mem_filter.mp (mem_sdiff.mp hg).1
  obtain ⟨hw',hr'⟩ := mem_filter.mp (mem_sdiff.mp hl).1
  obtain ⟨_,hg1,_,hg2⟩ := (short_words _ _ _ _).mp hw
  obtain ⟨_,hl1,_,hl2⟩ := (short_words _ _ _ _).mp hw'
  obtain ⟨a,ha,hga⟩ := pal_split hg1 hr
  obtain ⟨b,_,hlb⟩ := pal_split hl1 hr'
  change g.take (m/2) = l.take (m/2) at he
  rw [he] at hga
  rw [hga,List.length_append,List.length_append] at hg1
  rw [hlb,List.length_append,List.length_append] at hl1
  rw [hga,List.sum_append,List.sum_append] at hg2
  rw [hlb,List.sum_append,List.sum_append] at hl2
  have hab := same_middle (r:=b) ha (by omega) (by omega)
  rw [hab] at hga
  exact hga.trans hlb.symm

theorem excess_spec (hH : 1 ≤ H) (hg : g ∈ excessLeft H m S) :
    (∀ x ∈ g, 0 < x) ∧ g.length = m/2 ∧
    (∀ d ≤ H, (segSums g).count d ≤ halfCap d) ∧ g.sum ≤ S/2 ∧
    ∃ d ∈ range (m+1), H ≤ (segSums g).count d := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hg
  obtain ⟨h,h'⟩ := mem_sdiff.mp hw
  obtain ⟨hh,hr⟩ := mem_filter.mp h
  obtain ⟨hp,hl,hv,hs⟩ := (short_words _ _ _ _).mp hh
  obtain ⟨a,_,ha⟩ := pal_split hl hr
  have hbad : ¬ ∀ d, (segSums w).count d ≤ lmCap d :=
    fun he => h' (mem_filter.mpr ⟨mem_layer.mpr ⟨⟨hp,hl,he⟩,hs⟩,hr⟩)
  push_neg at hbad
  obtain ⟨d,hd⟩ := hbad
  have hd' : 8*H < d := lt_of_not_ge fun ht => not_lt_of_ge (hv d ht) hd
  have hb := short_bound hp d
  unfold lmCap at hd
  refine ⟨fun x hx => hp x (List.mem_of_mem_take hx),by rw [List.length_take,hl]; omega,
    ?_,?_,d,mem_range.mpr (by omega),failed_half hp hl hr hv hH hd' (by omega)⟩
  · intro i hi
    have he := hv i (by omega)
    rw [ha] at he
    have ht := (join_lower (w.take (m/2)++a) (w.take (m/2)).reverse i).trans he
    rw [reversed_counts] at ht
    have := join_lower (w.take (m/2)) a i
    unfold lmCap at ht
    unfold halfCap
    omega
  · rw [ha,List.sum_append,List.sum_append,List.sum_reverse] at hs
    omega

end RulerInterval.Relative
#print axioms RulerInterval.Relative.excess_card
#print axioms RulerInterval.Relative.excess_spec
