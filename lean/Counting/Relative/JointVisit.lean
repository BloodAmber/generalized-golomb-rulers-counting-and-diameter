import Counting.Relative.JointPacking
import Counting.Relative.TargetBound

namespace RulerInterval.Relative.Joint
open Greedy Finset LMTransfer
variable {K m S : ℕ} {D : Finset ℕ}

def mask (K : ℕ) (D : Finset ℕ) (s : LMTransfer.State) : LMTransfer.State :=
  ⟨s.front,fun d => if d ≤ 64*K ∨ d ∈ D then s.used d else 0⟩

def thinState (K m : ℕ) (D : Finset ℕ) (g : List ℕ) :=
  mask K D (state (64*K+m) g)

lemma project_step {x : ℕ} {g : List ℕ} (hp : ∀ y ∈ x::g, 0 < y) :
    mask K D (LMTransfer.step (64*K+m) x (thinState K m D g)) = thinState K m D (x::g) := by
  unfold thinState
  rw [← transition _ hp]
  unfold mask LMTransfer.step
  simp only
  congr 1
  funext d
  split_ifs <;> rfl

lemma project_fit (K m : ℕ) (D : Finset ℕ) (g : List ℕ) :
    LMTransfer.fits (64*K) (thinState K m D g) ↔ LMTransfer.fits (64*K) (state (64*K) g) := by
  unfold LMTransfer.fits
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  have hh : d ≤ 64*K := Nat.le_of_lt_succ (mem_range.mp hd)
  simp [thinState,mask,state,hh,show d ≤ 64*K+m by omega]

def failAll (D : Finset ℕ) (g : List ℕ) := ∀ d ∈ D, d ≤ (segSums g).count d
instance (D : Finset ℕ) (g : List ℕ) : Decidable (failAll D g) := by
  unfold failAll; infer_instance

def visit (K m : ℕ) (D : Finset ℕ) : ℕ → ℕ → LMTransfer.State → ℕ
  | 0, L, s => if L = 0 ∧ LMTransfer.fits (64*K) s ∧ ∀ d ∈ D, d ≤ s.used d then 1 else 0
  | r+1, L, s => if LMTransfer.fits (64*K) s then
      ∑ x ∈ Icc 1 L, visit K m D r (L-x) (mask K D (LMTransfer.step (64*K+m) x s)) else 0

lemma visit_eq (hd : D ⊆ far K m) (r L : ℕ) {g : List ℕ} (hp : ∀ y ∈ g, 0 < y) :
    visit K m D r L (thinState K m D g) =
      ((words (64*K) r L (state (64*K) g)).filter fun l => failAll D (l.reverse ++ g)).card := by
  induction r generalizing L g with
  | zero =>
    have he : (∀ d ∈ D, d ≤ (thinState K m D g).used d) ↔ failAll D g := by
      unfold failAll
      refine forall_congr' fun d => forall_congr' fun h => ?_
      have hu := (mem_Icc.mp (hd h)).2
      simp [thinState,mask,state,h,show d ≤ 64*K+m by omega]
    rw [visit,words]
    simp only [project_fit,he]
    split_ifs <;> simp_all [and_assoc,Finset.filter_singleton]
  | succ r ih =>
    rw [visit,words]
    simp only [project_fit]
    split
    · rw [filter_biUnion,card_biUnion]
      · refine sum_congr rfl fun x hx => ?_
        have h : ∀ y ∈ x::g, 0 < y := List.forall_mem_cons.mpr ⟨(mem_Icc.mp hx).1,hp⟩
        rw [project_step h,ih _ h,transition _ h,filter_image,
          card_image_of_injective _ (by intro a b he; exact (List.cons.inj he).2)]
        simp [List.reverse_cons]
      · intro i _ j _ hij
        apply disjoint_left.mpr
        intro a ha hb
        obtain ⟨l,_,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
        obtain ⟨k,_,he⟩ := mem_image.mp (mem_filter.mp hb).1
        exact hij (List.cons.inj he).1.symm
    · simp

def fiber (K m S : ℕ) (D : Finset ℕ) :=
  visit K m D m S (thinState K m D [])

theorem fiber_eq (hd : D ⊆ far K m) :
    fiber K m S D = (intersect (partialWords (64*K) m S) (bad K m) D).card := by
  rw [fiber,visit_eq hd _ _ (by simp)]
  congr 1
  ext l
  simp only [intersect,partialWords,mem_filter,List.append_nil,failAll,Marks.reversed_counts]
  refine and_congr_right fun _ => ⟨fun h d hd' => mem_filter.mpr
    ⟨hd hd',decide_eq_true (h d hd')⟩,fun h d hd' => of_decide_eq_true (mem_filter.mp (h hd')).2⟩

end RulerInterval.Relative.Joint
#print axioms RulerInterval.Relative.Joint.fiber_eq
