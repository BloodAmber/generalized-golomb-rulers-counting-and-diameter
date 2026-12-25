import Counting.Complements.SignedClasses

namespace SignedCover
open Adjacency Finset
open scoped Classical

noncomputable def contribution (p : ℕ → Bool) (T : ℕ) (P : Gaps → Bool) (q : Shape) : ℤ :=
  let b := blocks q.2.1.toList
  let l := singles q.2.1.toList
  if hl : l ≠ [] then
    (∑ _i : Fin (b.length+1), ∑ a ∈ b.permutations.toFinset,
      marked (mixed a l) (firstLate a l hl) (test p T q.1 q.2.2 P)) /
      (((b.length+1).factorial : ℤ) * multiplicityFact l)
  else 0

lemma contribution_eq {T : ℕ} {ws : Gaps} {p : ℕ → Bool} (hs : ws.Pairwise (· ≤ ·))
    (hl : ∃ x ∈ ws, p x = false) (P : Gaps → Bool) {q : Shape} (hq : q ∈ classes p ws) :
    contribution p T P q = ((((validWords T ws).filter P).toFinset.filter
      (fun w => shape p w = q)).card : ℤ) := by
  obtain ⟨hu,hv,hn,hw⟩ := class_spec hl hq
  have hn' : inventory q ≠ [] := by simp [inventory,mixed,hn]
  have he := shape_count (T:=T) hs hu hv hn' hw P
  rw [inventory_eq] at he
  unfold contribution
  dsimp only
  rw [dif_pos hn,block_factor _ hn]
  have hpos := multiplicityFact_pos (singles q.2.1.toList)
  rw [Int.mul_ediv_cancel_left _ (by positivity)]
  exact he

/-- For any choice of early values and any bin, sum the normalized signed
covers of the contracted shapes. Shapes here describe a finite index set,
not a prescription for implementing the block transfer. -/
theorem contracted {T : ℕ} {ws : Gaps} {p : ℕ → Bool} (hs : ws.Pairwise (· ≤ ·))
    (hl : ∃ x ∈ ws, p x = false) (P : Gaps → Bool) :
    (∑ q ∈ classes p ws, contribution p T P q) = (((validWords T ws).filter P).length : ℤ) := by
  let F := ((validWords T ws).filter P).toFinset
  have hm : ∀ w ∈ F, shape p w ∈ classes p ws := by
    intro w hw
    have hw' := (List.mem_filter.mp (List.mem_toFinset.mp hw)).1
    have hp := ((mem_validWords_iff T hs w).mp hw').1
    exact mem_image.mpr ⟨w,List.mem_toFinset.mpr (List.mem_permutations.mpr hp),rfl⟩
  calc
    _ = ∑ q ∈ classes p ws, ∑ _w ∈ F.filter (fun w => shape p w = q), (1 : ℤ) := by
      refine sum_congr rfl fun q hq => ?_
      rw [contribution_eq hs hl P hq,sum_const,nsmul_eq_mul,mul_one]
    _ = ∑ _w ∈ F, (1 : ℤ) := sum_fiberwise_of_maps_to hm _
    _ = _ := by
      unfold F
      rw [sum_const,nsmul_eq_mul,mul_one,List.toFinset_card_of_nodup ((nodup_validWords T ws).filter P)]

end SignedCover
#print axioms SignedCover.contracted
