import Foundations.PointLists

open Greedy ExactRuler
namespace Marks

def marks (g : List ℕ) := (points 0 g).toFinset
def sorted (A : Finset ℕ) := A.sort (· ≤ ·)
def diameter (A : Finset ℕ) := (sorted A).getLast?.getD 0
def admissible (m : ℕ) (A : Finset ℕ) :=
  A.card = m+1 ∧ (sorted A).head? = some 0 ∧
  ∀ d, (differences (sorted A)).count d ≤ d-1

def optimal (m : ℕ) (A : Finset ℕ) :=
  admissible m A ∧ ∀ B, admissible m B → diameter A ≤ diameter B

lemma sorted_marks {g : List ℕ} (hp : ∀ d ∈ g, 0 < d) :
    sorted (marks g) = points 0 g := by
  have hs := ordered 0 g hp
  exact (List.toFinset_sort _ (hs.imp (fun h => ne_of_lt h))).mpr (hs.imp (fun h => le_of_lt h))

lemma diam {g : List ℕ} (hp : ∀ d ∈ g, 0 < d) : diameter (marks g) = g.sum := by
  simp [diameter,sorted_marks hp,last_point]

lemma decode {m : ℕ} {A : Finset ℕ} (ha : admissible m A) :
    ∃ g, Valid lmCap m g ∧ marks g = A := by
  obtain ⟨hc,hz,hd⟩ := ha
  have hs : (sorted A).Pairwise (· < ·) := Finset.sort_sorted_lt A
  have hn : (sorted A).length = m+1 := by rw [sorted,Finset.length_sort,hc]
  cases he : sorted A with
  | nil => simp [he] at hn
  | cons a l =>
    rw [he] at hz hs
    have : a = 0 := Option.some.inj hz
    subst a
    obtain ⟨g,hp,hg⟩ := recover 0 l hs
    have he' := he.trans hg.symm
    rw [he',length_points] at hn
    rw [he',distances] at hd
    refine ⟨g,⟨hp,by omega,hd⟩,?_⟩
    rw [marks,← he',sorted,Finset.sort_toFinset]

lemma encode {m : ℕ} {g : List ℕ} (hg : Valid lmCap m g) : admissible m (marks g) := by
  have hh := sorted_marks hg.1
  have hl := congrArg List.length hh
  rw [sorted,Finset.length_sort,length_points,hg.2.1] at hl
  unfold admissible
  rw [hh,distances]
  exact ⟨hl,rfl,hg.2.2⟩

lemma optimal_iff {m : ℕ} {g : List ℕ} (hg : Valid lmCap m g) :
    optimal m (marks g) ↔ Minimal lmCap m g := by
  constructor
  · intro h
    refine ⟨hg,fun l hl => ?_⟩
    simpa only [diam hg.1,diam hl.1] using h.2 _ (encode hl)
  · intro h
    refine ⟨encode hg,fun B hB => ?_⟩
    obtain ⟨l,hl,rfl⟩ := decode hB
    rw [diam hg.1,diam hl.1]
    exact h.2 l hl

#print axioms decode
#print axioms optimal_iff

def orbit (A : Finset ℕ) := ({A,A.image (diameter A - ·)} : Finset (Finset ℕ))

lemma orbit_marks {g : List ℕ} (hp : ∀ d ∈ g, 0 < d) :
    orbit (marks g) = {marks g, marks g.reverse} := by
  rw [orbit,diam hp]
  have he : marks g.reverse = (marks g).image (g.sum - ·) := by
    ext a
    simp [marks,reflect]
  rw [he]

lemma marks_injective {g h : List ℕ} (hg : ∀ d ∈ g, 0 < d)
    (hh : ∀ d ∈ h, 0 < d) (he : marks g = marks h) : g = h :=
  unique _ _ ((sorted_marks hg).symm.trans ((congrArg sorted he).trans (sorted_marks hh)))

#print axioms orbit_marks
end Marks
