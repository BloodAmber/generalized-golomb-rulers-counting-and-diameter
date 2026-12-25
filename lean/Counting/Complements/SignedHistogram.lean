import Counting.Complements.SignedLocal

namespace SignedCover
open Adjacency Pieces ComplementPairs.Stage Finset Greedy
open scoped Classical

abbrev Bin (h : ℕ) := Fin (h+1) → ℕ

def band (T h : ℕ) (w : Gaps) : Bin h :=
  fun k => (segSums w).count (T+k.val)

def ports (T h : ℕ) (ws u v : Gaps) (t : List Token) : Bin h :=
  fun k => ws.count (T+k.val) + ∑ j ∈ range (T/2+1), localRow T j k.val v u t

noncomputable def portTest {h : ℕ} (T : ℕ) (ws u v : Gaps) (P : Bin h → Bool)
    (t : List Token) : ℤ :=
  if Path (color T (h+1)) t ∧ valid T v u t ∧ P (ports T h ws u v t) then 1 else 0

variable {T h : ℕ} {ws u v : Gaps} {t : List Token}

theorem ports_eq (hh : 2*h < T) (hp : ∀ x ∈ ws, 0 < x)
    (hw : (unpack (u,t,v)).Perm ws) (ht : Path (color T (h+1)) t)
    (ha : AdjOk T (unpack (u,t,v))) :
    ports T h ws u v t = band T h (unpack (u,t,v)) := by
  funext k
  have hp' := fun x hx => hp x (hw.mem_iff.mp hx)
  unfold ports band
  rw [row_sum (by omega : 2*k.val < T) hp' ha,hw.count_eq]
  exact congrArg (_ + ·) (sum_congr rfl fun j _ =>
    (local_row (ht.safe u v) k.isLt ha (j:=j)).symm)

lemma portTest_eq (hh : 2*h < T) (hp : ∀ x ∈ ws, 0 < x)
    (hw : (unpack (u,t,v)).Perm ws) (P : Bin h → Bool) :
    portTest T ws u v P t =
    test (color T (h+1)) T u v (P ∘ band T h) t := by
  unfold portTest test
  by_cases ht : Path (color T (h+1)) t
  · rw [← local_valid (ht.safe u v)]
    by_cases ha : AdjOk T (unpack (u,t,v))
    · rw [ports_eq hh hp hw ht ha]; rfl
    · simp [ha]
  · simp [ht]

noncomputable def localMass (T : ℕ) (ws : Gaps) (P : Bin h → Bool) (q : Shape) : ℤ :=
  let b := blocks q.2.1.toList
  let l := singles q.2.1.toList
  if hl : l ≠ [] then
    (∑ _i : Fin (b.length+1), ∑ a ∈ b.permutations.toFinset,
      marked (mixed a l) (firstLate a l hl) (portTest T ws q.1 q.2.2 P)) /
      (((b.length+1).factorial : ℤ) * multiplicityFact l)
  else 0

theorem local_histogram (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ x ∈ ws, 0 < x)
    (hh : 2*h < T) (hl : ∃ x ∈ ws, color T (h+1) x = false) (P : Bin h → Bool) :
    (∑ q ∈ classes (color T (h+1)) ws, localMass T ws P q) =
      (((validWords T ws).filter (P ∘ band T h)).length : ℤ) := by
  rw [← contracted hs hl]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨_,_,hn,hw⟩ := class_spec hl hq
  unfold localMass contribution
  dsimp only
  rw [dif_pos hn,dif_pos hn,block_factor _ hn,block_factor _ hn]
  congr 2
  refine sum_congr rfl fun t ht => portTest_eq hh hp ?_ P
  exact (unpack_perm (List.mem_permutations.mp (List.mem_toFinset.mp ht))).trans hw

end SignedCover
#print axioms SignedCover.ports_eq
#print axioms SignedCover.local_histogram
