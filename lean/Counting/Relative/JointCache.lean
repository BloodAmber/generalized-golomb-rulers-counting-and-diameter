import Counting.Relative.JointMirror

namespace RulerInterval.Relative.Joint
open Greedy Finset LMTransfer
variable {K m : ℕ} {D : Finset ℕ} {g l p : List ℕ}

lemma append_thin (hp : ∀ x ∈ p, 0 < x) (hg : ∀ x ∈ g, 0 < x)
    (hl : ∀ x ∈ l, 0 < x) (he : thinState K m D g = thinState K m D l) :
    thinState K m D (p++g) = thinState K m D (p++l) := by
  induction p with
  | nil => exact he
  | cons x p ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp hp
    rw [List.cons_append,List.cons_append,← project_step (by
      simp only [List.forall_mem_cons,List.forall_mem_append]; exact ⟨hx,ht,hg⟩),
      ← project_step (by
      simp only [List.forall_mem_cons,List.forall_mem_append]; exact ⟨hx,ht,hl⟩),ih ht]

def accept (K : ℕ) (D : Finset ℕ) (w : List ℕ) := legalTo (64*K) w ∧ failAll D w

lemma replace_thin (hd : D ⊆ far K m) (hp : ∀ x ∈ p, 0 < x)
    (hg : ∀ x ∈ g, 0 < x) (hl : ∀ x ∈ l, 0 < x)
    (he : thinState K m D g = thinState K m D l) :
    accept K D (p++g) ↔ accept K D (p++l) := by
  have e := append_thin hp hg hl he
  unfold accept
  rw [← fits_to,← fits_to,← project_fit K m D,← project_fit K m D,e]
  apply and_congr_right
  intro _
  unfold failAll
  refine forall_congr' fun d => forall_congr' fun h => ?_
  have hu := (mem_Icc.mp (hd h)).2
  have h' := congrArg (fun s : LMTransfer.State => s.used d) e
  simp [thinState,mask,state,h,show d ≤ 64*K+m by omega] at h'
  rw [h']

lemma around_thin (hd : D ⊆ far K m) (hp : ∀ x ∈ p, 0 < x) (hr : p.reverse = p)
    (hg : ∀ x ∈ g, 0 < x) (hl : ∀ x ∈ l, 0 < x)
    (he : thinState K m D g = thinState K m D l) :
    accept K D (around g p) ↔ accept K D (around l p) := by
  have rev (w : List ℕ) : accept K D w.reverse ↔ accept K D w := by
    simp only [accept,reverse_legal,failAll,Marks.reversed_counts]
  have hg' : ∀ x ∈ g.reverse ++ p, 0 < x := by
    simp only [List.forall_mem_append,List.mem_reverse]; exact ⟨hg,hp⟩
  have hl' : ∀ x ∈ l.reverse ++ p, 0 < x := by
    simp only [List.forall_mem_append,List.mem_reverse]; exact ⟨hl,hp⟩
  unfold around
  rw [replace_thin hd hg' hg hl he,← rev (g.reverse ++ p ++ l),
    List.reverse_append,List.reverse_append,List.reverse_reverse,hr,← List.append_assoc,
    replace_thin hd hl' hg hl he]

theorem mirror_cache (hd : D ⊆ far K m) (r L : ℕ)
    (hg : ∀ x ∈ g, 0 < x) (hl : ∀ x ∈ l, 0 < x)
    (hn : g.length = l.length) (he : thinState K m D g = thinState K m D l) :
    mirror K m D r L g = mirror K m D r L l := by
  rw [mirror_count,mirror_count]
  congr 1
  ext p
  simp only [mem_filter,mem_frames]
  have hlen : (around g p).length = (around l p).length := by simp [around,hn]
  rw [hlen]
  by_cases h : (∀ x ∈ p, 0 < x) ∧ p.reverse = p
  · have ha := around_thin hd h.1 h.2 hg hl he
    unfold accept at ha
    tauto
  · tauto

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.mirror_cache
