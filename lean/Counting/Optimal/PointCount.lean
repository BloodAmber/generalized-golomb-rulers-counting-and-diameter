import Foundations.PointSets
import Counting.Optimal.CountLayer

open Classical Greedy ExactRuler LMScale Real Filter
namespace Marks

def rulers (m : ℕ) := orbit '' {A | optimal m A}
def toSets (C : Finset (List ℕ)) := C.image marks

lemma toSets_eq {g : List ℕ} (hp : ∀ d ∈ g, 0 < d) :
    toSets (unoriented g) = orbit (marks g) := by
  simp [orbit_marks hp,toSets,unoriented]

lemma all_sets (m : ℕ) : rulers m = toSets '' minima m := by
  ext C
  constructor
  · rintro ⟨A,hA,rfl⟩
    change optimal m A at hA
    obtain ⟨g,hg,rfl⟩ := decode hA.1
    exact ⟨unoriented g,⟨g,(optimal_iff hg).mp hA,rfl⟩,toSets_eq hg.1⟩
  · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    change Minimal lmCap m g at hg
    exact ⟨marks g,(optimal_iff hg.1).mpr hg,(toSets_eq hg.1.1).symm⟩

lemma no_collision (m : ℕ) : Set.InjOn toSets (minima m) := by
  rintro _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩ he
  change Minimal lmCap m g at hg
  change Minimal lmCap m h at hh
  have hx : marks g ∈ toSets (unoriented h) := by
    rw [← he]
    simp [toSets,unoriented]
  rw [toSets_eq hh.1.1,orbit_marks hh.1.1] at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  apply (orientation_iff g h).mpr
  rcases hx with he' | he'
  · exact Or.inl (marks_injective hg.1.1 hh.1.1 he')
  · exact Or.inr (marks_injective hg.1.1 (fun d hd => hh.1.1 d (List.mem_reverse.mp hd)) he')

theorem optimal_ruler_count : ∀ᶠ m : ℕ in atTop,
    (rulers m).Finite ∧ 0 < (rulers m).ncard ∧
    |log ((rulers m).ncard : ℝ)-(m:ℝ)/2*(log (2*m:ℝ)-1)| ≤
      120*(m:ℝ)^((37:ℝ)/40) := by
  filter_upwards [optimal_count] with m hm
  rw [all_sets,Set.ncard_image_of_injOn (no_collision m)]
  exact ⟨hm.1.image _,hm.2⟩

#print axioms optimal_ruler_count
end Marks
