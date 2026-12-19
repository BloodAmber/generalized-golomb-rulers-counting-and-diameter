import Counting.Relative.AllRate

noncomputable section
namespace RulerInterval.Relative
open Greedy LMScale Finset Real LMTransfer Filter Topology Marks

def atSpan (S : ℕ) := orbit '' {A | diameter A = S ∧ ∃ r, admissible r A}

lemma orbit_injective {g h : List ℕ} (hg : ∀ d ∈ g, 0 < d) (hh : ∀ d ∈ h, 0 < d)
    (he : toSets (unoriented g) = toSets (unoriented h)) :
    unoriented g = unoriented h := by
  have hx : marks g ∈ toSets (unoriented h) := by rw [← he]; simp [toSets,unoriented]
  rw [toSets_eq hh,orbit_marks hh] at hx
  simp only [mem_insert,mem_singleton] at hx
  apply (orientation_iff g h).mpr
  rcases hx with he' | he'
  · exact Or.inl (marks_injective hg hh he')
  · exact Or.inr (marks_injective hg (fun d hd => hh d (List.mem_reverse.mp hd)) he')

theorem orbits_bounded {m S : ℕ}
    (bound : ∀ {r : ℕ} {g : List ℕ}, g ∈ LMTransfer.layer r S → r ≤ m) :
    (atSpan S).Finite ∧ (atSpan S).ncard = allSizes m S := by
  let B := (range (m+1)).biUnion fun r => classesAt r S
  have he : atSpan S = toSets '' (↑B : Set (Finset (List ℕ))) := by
    ext C
    constructor
    · rintro ⟨A,⟨ha,r,hr⟩,rfl⟩
      obtain ⟨g,hg,rfl⟩ := Marks.decode hr
      rw [diam hg.1] at ha
      have hw := mem_layer.mpr ⟨hg,ha⟩
      exact ⟨unoriented g,mem_biUnion.mpr ⟨r,mem_range.mpr
        (Nat.lt_succ_of_le (bound hw)),mem_image_of_mem _ hw⟩,toSets_eq hg.1⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨r,_,hr⟩ := mem_biUnion.mp hb
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hr
      obtain ⟨hv,hs⟩ := mem_layer.mp hg
      exact ⟨marks g,⟨(diam hv.1).trans hs,r,encode hv⟩,(toSets_eq hv.1).symm⟩
  have hi : Set.InjOn toSets B := by
    intro a ha b hb h
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp ha
    obtain ⟨s,_,hs⟩ := mem_biUnion.mp hb
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hr
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hs
    exact orbit_injective (mem_layer.mp hg).1.1 (mem_layer.mp hl).1.1 h
  rw [he,Set.ncard_image_of_injOn hi,Set.ncard_coe_Finset]
  refine ⟨B.finite_toSet.image _,?_⟩
  unfold B allSizes
  apply card_biUnion
  intro r _ s _ hrs
  apply Finset.disjoint_left.mpr
  intro b hb hc
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
  obtain ⟨l,hl,he⟩ := mem_image.mp hc
  apply hrs
  rw [← (mem_layer.mp hg).1.2.1,← (mem_layer.mp hl).1.2.1]
  rcases (orientation_iff l g).mp he with rfl|rfl <;> simp

theorem all_sizes_eq (K t : ℕ) :
    let m := K*(K+1)/2+t
    let S := greedySum lmCap (K+1) t
    (atSpan S).Finite ∧ (atSpan S).ncard = allSizes m S := by
  intro m S
  exact orbits_bounded fun hg => covers hg

theorem any_size_rate : ∀ᶠ K : ℕ in atTop, ∀ t ≤ K,
    let m := K*(K+1)/2+t
    let S := greedySum lmCap (K+1) t
    |(sumShort (cutoff K) m S:ℝ)/(2*(atSpan S).ncard)-1| ≤ exp (-((K:ℝ)^2/8)) := by
  filter_upwards [all_rate] with K h
  intro t ht m S
  rw [(all_sizes_eq K t).2]
  exact h t ht

end RulerInterval.Relative
#print axioms RulerInterval.Relative.all_sizes_eq
#print axioms RulerInterval.Relative.any_size_rate
