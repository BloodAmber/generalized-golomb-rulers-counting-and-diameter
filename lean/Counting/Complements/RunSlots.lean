import Counting.Complements.RunValues

namespace EarlyRank
open Adjacency Finset
noncomputable section
variable {d n : ℕ}

def stock (d n : ℕ) := witness (fun _ => 0 : Grid d n)

open scoped Classical in
def family (d n : ℕ) := (stock d n).permutations.toFinset.filter (AdjOk (T d))

lemma mem (w : List ℕ) (d n : ℕ) :
    w ∈ family d n ↔ w.Perm (stock d n) ∧ AdjOk (T d) w := by
  classical
  simp [family,List.mem_permutations]

lemma belongs (X : Grid d n) : witness X ∈ family d n :=
  (mem _ _ _).mpr ⟨same X (fun _ => 0) _,valid _ _⟩

/-- X tests only the early subword. Y and the saturation conditions
test only rows at and above the cut, with constants from the inventory. -/
def tests (X Y : Grid d n) (w : List ℕ) :=
  (∀ s, left w s = (X s).val) ∧
  (∀ i : Fin d, hitA w i = (stock d n).count (low i)) ∧
  (∀ s, hitB w s = (Y s).val)

open scoped Classical in
def table (d n : ℕ) : Matrix (Grid d n) (Grid d n) ℝ :=
  Matrix.of fun X Y => (((family d n).filter (tests X Y)).card : ℝ)

lemma entry (X Y : Grid d n) :
    table d n X Y ≠ 0 ↔ ∃ w ∈ family d n, tests X Y w := by
  classical
  simp [table,← Finset.nonempty_iff_ne_empty,Finset.Nonempty]

theorem support (X Y : Grid d n) (h : table d n X Y ≠ 0) : Y ≤ X := by
  obtain ⟨w,hw,hl,ha,hb⟩ := (entry X Y).mp h
  intro s
  have he := ((mem w d n).mp hw).1.count_eq (low s.val.1)
  have hle := constraint w s
  rw [ha,hb,hl,he] at hle
  exact Nat.le_of_add_le_add_left hle

theorem diagonal (X : Grid d n) : table d n X X ≠ 0 := by
  refine (entry X X).mpr ⟨witness X,belongs X,fun s => (values X s).1,?_,
    fun s => (values X s).2⟩
  intro i
  exact (countA X (indices d n) i).1.trans
    (((mem _ d n).mp (belongs X)).1.count_eq (low i))

theorem early_rank (d n : ℕ) :
    (stock d n).length = 5*(d.choose 2*n)+1 ∧
    (∀ z ∈ stock d n, 0 < z) ∧ (family d n).Nonempty ∧
    (table d n).rank = (n+1)^(d.choose 2) := by
  refine ⟨?_,positive _ _,⟨_,belongs (fun _ => 0)⟩,?_⟩
  · simp [stock,witness,size,indices,Idx,cells]
  · have h := RunContacts.grid_rank (table d n).transpose
      (fun i => diagonal i) (fun x y => support y x)
    rw [Matrix.rank_transpose,cells] at h
    exact h

end
end EarlyRank
#print axioms EarlyRank.columns
#print axioms EarlyRank.support
#print axioms EarlyRank.diagonal
#print axioms EarlyRank.early_rank
