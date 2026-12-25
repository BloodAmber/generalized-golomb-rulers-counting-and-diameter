import Counting.Complements.SignedEdges

namespace SignedCover
open Equiv Equiv.Perm Adjacency Finset
open scoped Classical

def nodeOf (xs : List Token) : Vertex xs → Node := Option.map xs.get

noncomputable def edgeList (xs : List Token) (p : Perm (Vertex xs)) : List Arc :=
  (univ.toList.map (fun a => (a,p a))).map (Prod.map (nodeOf xs) (nodeOf xs))

lemma decoded_edges (xs : List Token) (p : Perm (Vertex xs))
    (hp : p ∈ covers _) (hc : p.IsCycle) :
    (edgeList xs p).Perm (arcs none (readOrder xs p)) := by
  have h := (cycle_edges none p hp hc).map (Prod.map (nodeOf xs) (nodeOf xs))
  rw [links_map] at h
  have hz : (p.toList none)[0]? = some none := by
    have hr := mem_support.mpr ((mem_filter.mp hp).2 none)
    rw [List.getElem?_eq_getElem (length_toList_pos_of_mem_support _ _ hr),toList_getElem_zero p _ hr]
  have hn : none ∉ (p.toList none).tail := by
    have hd := Equiv.Perm.nodup_toList p none
    cases hw : p.toList none with
    | nil => simp
    | cons a t =>
      rw [hw] at hd hz
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hz
      subst a
      exact (List.nodup_cons.mp hd).1
  have he : (p.toList none).tail.map (nodeOf xs) = (readOrder xs p).map some := by
    rw [readOrder,List.map_map]
    apply List.map_congr_left
    intro a ha
    cases a with
    | none => contradiction
    | some i => rfl
  rw [he] at h
  exact h

variable {T h : ℕ}

noncomputable def graphSum (xs : List Token) (r : Vertex xs) (T : ℕ)
    (ws u v : Gaps) (P : Bin h → Bool) : ℤ :=
  ∑ p ∈ covers (Vertex xs), edgeTest T ws u v P (edgeList xs p) *
    (Int.cast (∑ S ∈ (p.cycleFactorsFinset.erase (p.cycleOf r)).powerset,
      ∏ q ∈ S, weight q : ℤ) : ℤ)

lemma graphSum_eq (xs : List Token) (r : Vertex xs) (ws u v : Gaps) (P : Bin h → Bool) :
    graphSum xs r T ws u v P = marked xs r (portTest T ws u v P) := by
  have hf : ∀ p ∈ covers (Vertex xs), ∀ x, p x ≠ x := fun p hp => (mem_filter.mp hp).2
  unfold graphSum marked
  rw [weighted r _ hf,weighted r _ hf]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨ha,hb⟩ := mem_filter.mp hp
  rw [edge_perm ws u v P (decoded_edges xs p ha hb),edge_read]

noncomputable def graphMass (T : ℕ) (ws : Gaps) (P : Bin h → Bool) (q : Shape) : ℤ :=
  let b := blocks q.2.1.toList
  let l := singles q.2.1.toList
  if hl : l ≠ [] then
    (∑ _i : Fin (b.length+1), ∑ a ∈ b.permutations.toFinset,
      graphSum (mixed a l) (firstLate a l hl) T ws q.1 q.2.2 P) /
      (((b.length+1).factorial : ℤ) * multiplicityFact l)
  else 0

/-- Every edge of the cover is tested and charged, including edges outside
the sentinel cycle. The signed sum removes those covers exactly. -/
theorem graph_histogram {ws : Gaps} (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ x ∈ ws, 0 < x)
    (hh : 2*h < T) (hl : ∃ x ∈ ws, Pieces.color T (h+1) x = false) (P : Bin h → Bool) :
    (∑ q ∈ classes (Pieces.color T (h+1)) ws, graphMass T ws P q) =
      (((validWords T ws).filter (P ∘ band T h)).length : ℤ) := by
  rw [← local_histogram hs hp hh hl]
  simp only [graphMass,graphSum_eq,localMass]

end SignedCover
#print axioms SignedCover.graphSum_eq
#print axioms SignedCover.graph_histogram
