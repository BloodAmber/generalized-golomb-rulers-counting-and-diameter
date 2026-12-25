import Counting.Complements.SignedMatrix
import Counting.Complements.SignedGraph
import Mathlib.Algebra.MonoidAlgebra.Defs

namespace SignedCover
open Adjacency Pieces ComplementPairs.Stage Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section
variable {h T : ℕ}

def charge (T h : ℕ) (u v : Gaps) (e : Arc) : Bin h :=
  fun k => ∑ j ∈ range (T/2+1), edgeRow T j k.val u v e

def allowed (T h : ℕ) (u v : Gaps) (e : Arc) :=
  guard (color T (h+1)) e.1 e.2 ∧ edgeOk T u v e

def arcAt (xs : List Token) (i j : Vertex xs) : Arc := (nodeOf xs i,nodeOf xs j)

def kernel (xs : List Token) (T h : ℕ) (u v : Gaps) :
    Matrix (Vertex xs) (Vertex xs) (AddMonoidAlgebra ℤ (Bin h)) :=
  Matrix.of fun j i => if i ≠ j ∧ allowed T h u v (arcAt xs i j) then
    AddMonoidAlgebra.single (charge T h u v (arcAt xs i j)) 1 else 0

def readBin (T : ℕ) (ws u v : Gaps) (P : Bin h → Bool) :
    AddMonoidAlgebra ℤ (Bin h) →+ ℤ :=
  Finsupp.liftAddHom fun b =>
    if AdjOk T v ∧ P (totals T h ws u v [] + b) then AddMonoidHom.id ℤ else 0

lemma totals_eq (xs : List Token) (p : Perm (Vertex xs)) (ws u v : Gaps) :
    totals T h ws u v (edgeList xs p) = totals T h ws u v [] +
      ∑ i, charge T h u v (arcAt xs i (p i)) := by
  funext k
  simp only [totals,Pi.add_apply,sum_apply,charge,List.map_nil,List.sum_nil,add_zero,
    edgeList,List.map_map,Finset.sum_map_toList,Function.comp_def,Prod.map_apply,arcAt]
  rw [sum_add_distrib,add_assoc,sum_comm (s := range (T/2+1))]


lemma read_term (xs : List Token) (p : Perm (Vertex xs)) (hp : p ∈ covers _)
    (ws u v : Gaps) (P : Bin h → Bool) :
    readBin T ws u v P (term (kernel xs T h u v) p) =
    edgeTest T ws u v P (edgeList xs p) := by
  have he : edgeTest T ws u v P (edgeList xs p) =
      if (∀ i, allowed T h u v (arcAt xs i (p i))) ∧
        (AdjOk T v ∧ P (totals T h ws u v (edgeList xs p))) then 1 else 0 := by
    unfold edgeTest
    apply if_congr _ rfl rfl
    simp only [edgeList,List.forall_mem_map,Finset.mem_toList,mem_univ,forall_const,
      Prod.map_apply,allowed,arcAt,forall_and]
    tauto
  rw [he,totals_eq]
  by_cases ha : ∀ i, allowed T h u v (arcAt xs i (p i))
  · have eq : term (kernel xs T h u v) p =
        AddMonoidAlgebra.single (∑ i, charge T h u v (arcAt xs i (p i))) (1 : ℤ) := by
      unfold term
      trans ∏ i, AddMonoidAlgebra.single (charge T h u v (arcAt xs i (p i))) (1 : ℤ)
      · exact prod_congr rfl fun i _ => if_pos ⟨Ne.symm ((mem_filter.mp hp).2 i),ha i⟩
      rw [AddMonoidAlgebra.prod_single,prod_const_one]
    rw [eq,readBin]
    unfold AddMonoidAlgebra.single
    refine (Finsupp.liftAddHom_apply_single (fun b : Bin h =>
      if AdjOk T v ∧ P (totals T h ws u v [] + b) then AddMonoidHom.id ℤ else 0)
      (∑ i, charge T h u v (arcAt xs i (p i))) 1).trans ?_
    split
    · next h => rw [if_pos ⟨ha,h⟩]; rfl
    · next h => rw [if_neg (fun g => h g.2)]; rfl
  · rw [if_neg (fun hh => ha hh.1)]
    push_neg at ha
    obtain ⟨i,hi⟩ := ha
    unfold term
    rw [prod_eq_zero (mem_univ i) (by simp [kernel,hi]),map_zero]

def runSum (xs : List Token) (r : Vertex xs) (T : ℕ)
    (ws u v : Gaps) (P : Bin h → Bool) : ℤ :=
  let M := kernel xs T h u v
  readBin T ws u v P (∑ S ∈ univ.filter (fun S : Finset (Vertex xs) => r ∉ S),
    (-1 : AddMonoidAlgebra ℤ (Bin h))^S.card *
    evaluate true (M.submatrix (Subtype.val : ↥S → Vertex xs) Subtype.val) *
    evaluate false (M.submatrix (Subtype.val : {x // x ∉ S} → Vertex xs) Subtype.val))

theorem runSum_eq (xs : List Token) (r : Vertex xs) (ws u v : Gaps) (P : Bin h → Bool) :
    runSum xs r T ws u v P = graphSum xs r T ws u v P := by
  have hz : ∀ i, kernel xs T h u v i i = 0 := by simp [kernel]
  have hf : ∀ p ∈ covers (Vertex xs), ∀ x, p x ≠ x := fun _ hp => (mem_filter.mp hp).2
  unfold runSum graphSum
  dsimp only
  rw [← matrix_runs _ r hz,map_sum,weighted r _ hf]
  exact sum_congr rfl fun p hp => read_term xs p (mem_filter.mp hp).1 ws u v P

def runMass (T : ℕ) (ws : Gaps) (P : Bin h → Bool) (q : Shape) : ℤ :=
  let b := blocks q.2.1.toList
  let l := singles q.2.1.toList
  if hl : l ≠ [] then
    (∑ _i : Fin (b.length+1), ∑ a ∈ b.permutations.toFinset,
      runSum (mixed a l) (firstLate a l hl) T ws q.1 q.2.2 P) /
      (((b.length+1).factorial : ℤ) * multiplicityFact l)
  else 0

theorem run_histogram {ws : Gaps} (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ x ∈ ws, 0 < x)
    (hh : 2*h < T) (hl : ∃ x ∈ ws, Pieces.color T (h+1) x = false) (P : Bin h → Bool) :
    (∑ q ∈ classes (Pieces.color T (h+1)) ws, runMass T ws P q) =
      (((validWords T ws).filter (P ∘ band T h)).length : ℤ) := by
  rw [← graph_histogram hs hp hh hl]
  simp only [runMass,runSum_eq,graphMass]

end
end SignedCover
#print axioms SignedCover.run_histogram
