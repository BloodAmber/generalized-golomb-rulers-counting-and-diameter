import Counting.LowerBounds.LayerShellGain
import Counting.LowerBounds.LayerMoments

noncomputable section
namespace RulerInterval.Layers
open Finset Shannon
variable {T R N L : ℕ} {q : ℕ → ℝ}

local notation "B" => band T R N
local notation "W" => shell T R N q

lemma Tail.top_eq (h : Tail N q) (hn : 0 < N) (ht : N*R ≤ T) (hr : 0 < R) :
    W (T+N*R) = q (N-1) := by
  have he : (N-1+1)*R = N*R := by rw [Nat.sub_add_cancel hn]
  have hj : (N-1)*R + R = N*R := by rw [← Nat.succ_mul]; exact he
  have hu := (h.steps (T:=T) (R:=R) (j:=N-1) (x:=T+N*R) (y:=T-(N-1)*R)
    (by omega) (by omega) (by omega) (by omega) le_rfl).1
  unfold survival band at hu
  rw [sum_eq_single_of_mem (T+N*R) (mem_Icc.mpr ⟨by omega,le_rfl⟩),if_pos le_rfl] at hu
  · exact hu
  · intro i hi hi'
    have := (mem_Icc.mp hi).2
    exact if_neg (by omega)

theorem Tail.profile (h : Tail N q) (hn : 0 < N) (hr : 0 < R)
    (ht : 2001*(N*R) ≤ T) (hl : 1 ≤ L) (hs : L ≤ 2*(N*R)+1) :
    Profile (T-N*R) (2*(N*R)) L B W := by
  have he : T-N*R+2*(N*R) = T+N*R := by omega
  have := Nat.mul_pos hn hr
  refine ⟨by omega,by omega,hl,hs,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact fun _ hb => mem_Icc.mp hb
  · intro b _
    unfold shell
    apply add_nonneg
    · exact ite_nonneg (sub_nonneg.mpr h.half) le_rfl
    refine sum_nonneg fun i hi => ?_
    have hp := sub_nonneg.mpr (h.mono i (mem_range.mp hi))
    exact add_nonneg (ite_nonneg hp le_rfl) (ite_nonneg hp le_rfl)
  · simpa using h.average (T:=T) (R:=R) (fun _ => 1)
  · rw [he]
    exact mem_Icc.mpr ⟨by omega,le_rfl⟩
  · rw [he,h.top_eq hn (by omega) hr]
    exact h.pos _ (by omega)

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Tail.profile
