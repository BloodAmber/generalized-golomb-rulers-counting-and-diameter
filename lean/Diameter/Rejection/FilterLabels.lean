import Foundations.Adjacency

namespace Sharpness
open Adjacency

theorem filter_labels (T : Nat) {ws : List Nat} (hs : ws.Pairwise (· ≤ ·)) (P : List Nat → Bool) :
    ((validPerms T ws).filter (fun p => P (p.map Prod.fst))).length =
    ((validWords T ws).filter P).length * multiplicityFact ws := by
  let lifted := ((validWords T ws).filter P).flatMap (liftWord ws.zipIdx)
  have hlifted_nd : lifted.Nodup := by
    refine nodup_flatMap_of_disjoint ((nodup_validWords T ws).filter P) ?_ ?_
    · intro w hw
      have hw' : w ∈ validWords T ws := (List.mem_filter.mp hw).1
      have hwperm : w.Perm (ws.zipIdx.map Prod.fst) := by
        rw [map_fst_zipIdx]
        exact ((mem_validWords_iff T hs w).mp hw').1
      exact nodup_liftWord w ws.zipIdx (zipIdx_nodup ws 0) hwperm
    · intro w₁ hw₁ w₂ hw₂ hne p hp₁ hp₂
      have hw₁' : w₁.Perm (ws.zipIdx.map Prod.fst) := by
        rw [map_fst_zipIdx]
        exact ((mem_validWords_iff T hs w₁).mp (List.mem_filter.mp hw₁).1).1
      have hw₂' : w₂.Perm (ws.zipIdx.map Prod.fst) := by
        rw [map_fst_zipIdx]
        exact ((mem_validWords_iff T hs w₂).mp (List.mem_filter.mp hw₂).1).1
      have hm₁ := ((mem_liftWord_iff w₁ ws.zipIdx (zipIdx_nodup ws 0) hw₁' p).mp hp₁).2
      have hm₂ := ((mem_liftWord_iff w₂ ws.zipIdx (zipIdx_nodup ws 0) hw₂' p).mp hp₂).2
      exact hne (hm₁.symm.trans hm₂)
  have hmem_iff : ∀ p, p ∈ lifted ↔ p ∈ (validPerms T ws).filter (fun p => P (p.map Prod.fst)) := by
    intro p
    rw [List.mem_filter, mem_validPerms_iff T hs p]
    simp only [lifted, List.mem_flatMap, List.mem_filter]
    constructor
    · rintro ⟨w, ⟨hw, hPw⟩, hp⟩
      have ⟨hwperm, hwAdj⟩ := (mem_validWords_iff T hs w).mp hw
      have hwperm' : w.Perm (ws.zipIdx.map Prod.fst) := by rwa [map_fst_zipIdx]
      have ⟨hpperm, hpmap⟩ := (mem_liftWord_iff w ws.zipIdx (zipIdx_nodup ws 0) hwperm' p).mp hp
      exact ⟨⟨hpperm, by unfold AdjOkItem; rwa [hpmap]⟩, by rwa [hpmap]⟩
    · rintro ⟨⟨hpperm, hpAdj⟩, hPp⟩
      refine ⟨p.map Prod.fst, ⟨?_, hPp⟩, ?_⟩
      · rw [mem_validWords_iff T hs]
        have hwperm : (p.map Prod.fst).Perm ws := by
          have := hpperm.map Prod.fst
          rwa [map_fst_zipIdx] at this
        exact ⟨hwperm, hpAdj⟩
      · have hwperm' : (p.map Prod.fst).Perm (ws.zipIdx.map Prod.fst) := hpperm.map Prod.fst
        exact (mem_liftWord_iff (p.map Prod.fst) ws.zipIdx (zipIdx_nodup ws 0) hwperm' p).mpr
          ⟨hpperm, rfl⟩
  have hperm_all : lifted.Perm ((validPerms T ws).filter (fun p => P (p.map Prod.fst))) :=
    perm_of_nodup_mem_iff hlifted_nd ((nodup_validPerms T ws).filter _) hmem_iff
  have hlen_lifted : lifted.length = ((validWords T ws).filter P).length * multiplicityFact ws := by
    refine length_flatMap_const (liftWord ws.zipIdx) (multiplicityFact ws) ((validWords T ws).filter P) ?_
    intro w hw
    have hwperm := ((mem_validWords_iff T hs w).mp (List.mem_filter.mp hw).1).1
    have hwperm' : w.Perm (ws.zipIdx.map Prod.fst) := by rwa [map_fst_zipIdx]
    rw [length_liftWord w ws.zipIdx (zipIdx_nodup ws 0) hwperm']
    exact multiplicityFact_perm hwperm
  rw [← hperm_all.length_eq, hlen_lifted]

#print axioms filter_labels

end Sharpness
