import Counting.Complements.FrontDecode
import Counting.Complements.FrontTable
import Counting.Complements.FrontSlots

namespace ComplementPairs.Stage
open Adjacency Finset
noncomputable section

variable {T c h m : ℕ} {ws : List ℕ}

def restore (T c : ℕ) (C : Code h m) : State :=
  fun g k => unpack T c C (fun a b => g a b + if a ≠ 0 ∧ b ≠ 0 then k a b else 0)

theorem restore_eq (hc : h < c) (hu : 2*c ≤ T) {w : List ℕ}
    (hm : w.length ≤ m) (he : ∀ a ∈ w, stage T a < c) :
    restore T c (encode T c h m w) = restrictEdges c (state T (c-h) w) := by
  have hd : 0 < c-h := by omega
  funext g k
  unfold restore restrictEdges
  rw [start_pool hd (by omega) hu he]
  apply unpack_eq hm _ hc hu
  intro f g hfg
  exact pool_support hd (by omega) hu he hfg

def predict (T c : ℕ) (ws : List ℕ) (F : ArrayTest) (C : Code h m) :=
  follow T c (mkOrder T ws) (fun R => F (readTail T c h R)) (restore T c C)

theorem frontier_law (hc : h < c) (hu : 2*c ≤ T)
    (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (G : List ℕ → ℝ) (F : ArrayTest) :
    avg (validWords T ws) (fun w => F (tailRows T c h w) * G (early T c w)) =
    avg (validWords T ws) (fun w =>
      predict T c ws F (encode T c h ws.length (early T c w)) * G (early T c w)) := by
  simp_rw [readTail_eq hc hu]
  have hd : 0 < c-h := by omega
  rw [follow_words hd (Nat.sub_le c h) hs hp hn G (fun R => F (readTail T c h R))]
  apply avg_congr
  intro w hw
  have hm : (early T c w).length ≤ ws.length :=
    List.length_filter_le _ _ |>.trans_eq ((mem_validWords_iff T hs w).mp hw).1.length_eq
  have he : ∀ a ∈ early T c w, stage T a < c := by
    intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  unfold predict
  rw [restore_eq hc hu hm he,follow_restrict _ _ _ (F:=fun R => F (readTail T c h R))
    (fun R => congrArg F (read_restrict T c h R))]

lemma code_card (h m : ℕ) : Fintype.card (Code h m) = (m+2)^((h+1)^2) := by
  simp [Code,Fintype.card_fun,pow_two,pow_mul]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.frontier_law
#print axioms ComplementPairs.Stage.code_card
