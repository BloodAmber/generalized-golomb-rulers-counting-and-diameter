import Counting.Relative.MirrorRelative

namespace RulerInterval.Relative
open Finset Greedy LMTransfer Marks

def center (D : ℕ) : List ℕ := if D = 0 then [] else [D]
def frame (x : ℕ) (p : List ℕ) := x::(p++[x])
def around (g p : List ℕ) := g.reverse ++ p ++ g

lemma center_props (D : ℕ) :
    (center D).length ≤ 1 ∧ (center D).sum = D ∧ (∀ x ∈ center D, 0 < x) ∧
      (center D).reverse = center D := by
  cases D <;> simp [center]

lemma center_unique {D : ℕ} {p : List ℕ} (hl : p.length ≤ 1) (hs : p.sum = D)
    (hp : ∀ x ∈ p, 0 < x) : center D = p := by
  cases p with
  | nil => simp [← hs,center]
  | cons x l =>
    have hx := hp x (by simp)
    have ht : l = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hl; omega)
    subst l
    simp [← hs,center,hx.ne']

lemma around_frame (g p : List ℕ) (x : ℕ) :
    around g (frame x p) = around (x::g) p := by
  simp [around,frame,List.append_assoc]

lemma unframe {p : List ℕ} (hl : 2 ≤ p.length) (hr : p.reverse = p) :
    ∃ x l, p = frame x l ∧ l.reverse = l := by
  obtain ⟨a,ha,he⟩ := pal_split (m:=p.length) rfl hr
  cases ht : p.take (p.length/2) with
  | nil =>
    have := congrArg List.length ht
    rw [List.length_take,List.length_nil] at this
    omega
  | cons x l =>
    rw [ht] at he
    have har : a.reverse = a := same_middle (by simpa using ha)
      (by simp) (by simp)
    refine ⟨x,l++a++l.reverse,he.trans ?_,?_⟩
    · simp [frame,List.append_assoc]
    · simp [har,List.append_assoc]

def frames (h : ℕ) : ℕ → ℕ → List ℕ → Finset (List ℕ)
  | 0,D,g => if LMTransfer.fits h (state h (around g (center D))) then {center D} else ∅
  | r+1,D,g => (Icc 1 (D/2)).biUnion fun x =>
      (frames h r (D-2*x) (x::g)).image (frame x)

theorem mem_frames (h r D : ℕ) (g p : List ℕ) :
    p ∈ frames h r D g ↔
    p.length/2 = r ∧ p.sum = D ∧ (∀ x ∈ p, 0 < x) ∧ p.reverse = p ∧
      legalTo h (around g p) := by
  induction r generalizing D g p with
  | zero =>
    rw [frames]
    obtain ⟨hl,hs,hp,hr⟩ := center_props D
    constructor
    · split
      · intro hmem
        rw [mem_singleton] at hmem
        subst p
        exact ⟨by omega,hs,hp,hr,(fits_to _ _).mp (by assumption)⟩
      · simp
    · rintro ⟨hl',hs',hp',_,hv⟩
      rw [← center_unique (by omega : p.length ≤ 1) hs' hp'] at hv ⊢
      rw [if_pos ((fits_to _ _).mpr hv),mem_singleton]
  | succ r ih =>
    rw [frames,mem_biUnion]
    constructor
    · rintro ⟨x,hx,he⟩
      obtain ⟨l,hl,rfl⟩ := mem_image.mp he
      obtain ⟨hn,hs,hp,hr,hv⟩ := (ih _ _ _).mp hl
      rw [mem_Icc] at hx
      refine ⟨?_,?_,?_,?_,by rwa [around_frame]⟩
      · simp [frame]; omega
      · simp [frame]; omega
      · simp only [frame,List.forall_mem_cons,List.forall_mem_append]
        exact ⟨hx.1,hp,hx.1,by simp⟩
      · simp [frame,hr]
    · rintro ⟨hn,hs,hp,hr,hv⟩
      obtain ⟨x,l,rfl,hl⟩ := unframe (by omega : 2 ≤ p.length) hr
      have hx := hp x (by simp [frame])
      rw [around_frame] at hv
      simp [frame] at hn hs
      refine ⟨x,mem_Icc.mpr ⟨hx,by omega⟩,mem_image.mpr ⟨l,(ih _ _ _).mpr
        ⟨by omega,by omega,fun y hy => hp y (by simp [frame,hy]),hl,hv⟩,rfl⟩⟩

end RulerInterval.Relative
#print axioms RulerInterval.Relative.mem_frames
