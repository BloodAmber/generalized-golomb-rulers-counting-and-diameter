import Counting.Relative.MirrorFrame

namespace RulerInterval.Relative
open Finset Greedy LMTransfer Marks
variable {h : ℕ} {g l p : List ℕ}

lemma append_state (hp : ∀ x ∈ p, 0 < x) (hg : ∀ x ∈ g, 0 < x)
    (hl : ∀ x ∈ l, 0 < x) (he : state h g = state h l) :
    state h (p++g) = state h (p++l) := by
  induction p with
  | nil => exact he
  | cons x p ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hp
    rw [List.cons_append,List.cons_append,← transition h (by
      simp only [List.forall_mem_cons,List.forall_mem_append]; exact ⟨hx,ht,hg⟩),
      ← transition h (by
      simp only [List.forall_mem_cons,List.forall_mem_append]; exact ⟨hx,ht,hl⟩),ih ht]

lemma replace_right (hp : ∀ x ∈ p, 0 < x) (hg : ∀ x ∈ g, 0 < x)
    (hl : ∀ x ∈ l, 0 < x) (he : state h g = state h l) :
    legalTo h (p++g) ↔ legalTo h (p++l) := by
  rw [← fits_to,← fits_to,append_state hp hg hl he]

lemma reverse_legal (h : ℕ) (p : List ℕ) : legalTo h p.reverse ↔ legalTo h p := by
  simp only [legalTo,reversed_counts]

/-- The previous half can be replaced on both sides, even when pairs
straddle the axis. Reverse the intermediate asymmetric word once. -/
theorem around_congr (hp : ∀ x ∈ p, 0 < x) (hr : p.reverse = p)
    (hg : ∀ x ∈ g, 0 < x) (hl : ∀ x ∈ l, 0 < x) (he : state h g = state h l) :
    legalTo h (around g p) ↔ legalTo h (around l p) := by
  have hg' : ∀ x ∈ g.reverse ++ p, 0 < x := by
    simp only [List.forall_mem_append,List.mem_reverse]; exact ⟨hg,hp⟩
  have hl' : ∀ x ∈ l.reverse ++ p, 0 < x := by
    simp only [List.forall_mem_append,List.mem_reverse]; exact ⟨hl,hp⟩
  unfold around
  rw [replace_right hg' hg hl he,← reverse_legal h (g.reverse ++ p ++ l),
    List.reverse_append,List.reverse_append,List.reverse_reverse,hr,← List.append_assoc,
    replace_right hl' hg hl he]

theorem frames_congr (r D : ℕ) (hg : ∀ x ∈ g, 0 < x) (hl : ∀ x ∈ l, 0 < x)
    (he : state h g = state h l) : frames h r D g = frames h r D l := by
  ext p
  rw [mem_frames,mem_frames]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hp =>
    and_congr_right fun hr => around_congr hp hr hg hl he

def mirrorDP (h : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0,D,g => if LMTransfer.fits h (state h (around g (center D))) then 1 else 0
  | r+1,D,g => if LMTransfer.fits h (state h g) then
      ∑ x ∈ Icc 1 (D/2), mirrorDP h r (D-2*x) (x::g) else 0

theorem dp_count (h r D : ℕ) (g : List ℕ) :
    mirrorDP h r D g = (frames h r D g).card := by
  induction r generalizing D g with
  | zero => rw [mirrorDP,frames]; split <;> simp
  | succ r ih =>
    rw [mirrorDP]
    split
    next =>
      rw [frames,card_biUnion]
      · apply sum_congr rfl
        intro x _
        have hi : Function.Injective (frame x) := by
          intro a b h; simpa [frame] using h
        rw [ih,card_image_of_injective _ hi]
      · intro i _ j _ hij
        apply disjoint_left.mpr
        intro p hp hq
        obtain ⟨a,_,rfl⟩ := mem_image.mp hp
        obtain ⟨b,_,he⟩ := mem_image.mp hq
        exact hij (List.cons.inj he).1.symm
    next hbad =>
      symm
      rw [card_eq_zero]
      ext p
      simp only [mem_frames,Finset.not_mem_empty,iff_false]
      rintro ⟨_,_,_,_,hv⟩
      exact hbad ((fits_to _ _).mpr (suffix_to hv))

theorem dp_congr (r D : ℕ) (hg : ∀ x ∈ g, 0 < x) (hl : ∀ x ∈ l, 0 < x)
    (he : state h g = state h l) : mirrorDP h r D g = mirrorDP h r D l := by
  rw [dp_count,dp_count,frames_congr r D hg hl he]

end RulerInterval.Relative
#print axioms RulerInterval.Relative.dp_count
#print axioms RulerInterval.Relative.dp_congr
