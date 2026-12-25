import Counting.Complements.PieceDegrees
import Counting.Complements.FrontDecode
import Counting.Exact.ShortState

namespace Pieces
open Orientation Adjacency ComplementPairs.Stage Greedy Finset
noncomputable section

structure Config where
  T : ℕ
  c : ℕ
  h : ℕ
  ws : List ℕ
  hc : h < c
  hu : 2*c ≤ T
  hs : ws.Pairwise (· ≤ ·)
  hp : ∀ y ∈ ws, 0 < y

namespace Config
variable (C : Config)

abbrev Index := (Bool × Fin (C.h+1) → Fin (C.ws.length+1)) ×
  (Fin (C.h+1) → Fin (C.ws.length+1))

def words := validWords C.T C.ws
def log := book C.T C.c C.h

def clamp (n : ℕ) : Fin (C.ws.length+1) :=
  ⟨min n C.ws.length,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

def profile (D : Book C.h) : C.Index :=
  (fun i => C.clamp (degree D (some i)),
   fun k => C.clamp (score C.T C.c (part true D) (C.T/2) k.val))

def freq (d : C.Index) : Node C.h → ℕ
  | none => 1
  | some i => (d.1 i).val

lemma valid {w : List ℕ} (hw : w ∈ C.words) : w.Perm C.ws ∧ AdjOk C.T w :=
  (mem_validWords_iff _ C.hs w).mp hw

lemma degrees {w : List ℕ} (hw : w ∈ C.words) (x : Node C.h) :
    degree (C.log w) x = C.freq (C.profile (C.log w)) x := by
  cases x with
  | none => exact root _ _ _ _
  | some i =>
    exact (Nat.min_eq_left ((degree_bound _ _ _ _ (some i) (by simp)).trans_eq
      (C.valid hw).1.length_eq)).symm

lemma final_bound {w : List ℕ} (hw : w ∈ C.words) {k : ℕ} (hk : k ≤ C.h) :
    score C.T C.c (part true (C.log w)) (C.T/2) k ≤ C.ws.length := by
  obtain ⟨hperm,ha⟩ := C.valid hw
  have hp := fun i (hi : i ∈ w) => C.hp i (hperm.mem_iff.mp hi)
  have hl := LMTransfer.short_bound hp (C.T+k)
  rw [row_sum (by have := C.hu; have := C.hc; omega : 2*k < C.T) hp ha] at hl
  have he := single_le_sum (f:=fun j => row C.T w j k) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_self (C.T/2)))
  have hs : score C.T C.c (part true (C.log w)) (C.T/2) k ≤ row C.T w (C.T/2) k := by
    rw [← score_eq C.hc hk ha]
    unfold score log
    exact (Nat.le_add_right _ _).trans_eq (split_agg _ _).symm
  rw [hperm.length_eq] at hl
  exact hs.trans (he.trans ((Nat.le_add_left _ _).trans hl))

def partialRows (D : Book C.h) (j k : ℕ) :=
  if j < C.c ∧ k ≤ C.h then score C.T C.c D j k else 0

def remaining (d : C.Index) (D : Book C.h) (j k : ℕ) :=
  if he : C.c ≤ j ∧ k ≤ C.h then score C.T C.c D j k +
    if j = C.T/2 then (d.2 ⟨k,Nat.lt_succ_of_le he.2⟩).val else 0 else 0

lemma read_late {w : List ℕ} (hw : w ∈ C.words) :
    tailRows C.T C.c C.h w =
      C.remaining (C.profile (C.log w)) (part false (C.log w)) := by
  funext j k
  unfold tailRows remaining
  split
  next he =>
    rw [late_score C.hc C.hu (C.valid hw).2 he.1 he.2]
    simp only [profile,clamp,Nat.min_eq_left (C.final_bound hw he.2)]
    rfl
  rfl

lemma read_early {w : List ℕ} (hw : w ∈ C.words) :
    earlyCells C.T C.c C.h w = C.partialRows (part true (C.log w)) := by
  funext j k
  exact early_score C.hc C.hu (C.valid hw).2 j k

end Config
end
end Pieces
#print axioms Pieces.Config.degrees
#print axioms Pieces.Config.read_late
#print axioms Pieces.Config.read_early
