import Counting.Complements.FrontBatch

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

variable {T c h : ℕ}

def reshadow (T d : ℕ) (R : State) : State :=
  fun g _ => R (fun a b => g (shade T d a) (shade T d b)) (fun _ _ => 0)

lemma reshadow_pool {d e : ℕ} (hle : d ≤ e) (w : List ℕ) (g : Cost) :
    reshadow T e (state T d w) g (fun _ _ => 0) = pool T e w g := by
  have hs (a : ℕ) : shade T e (shade T d a) = shade T e a := by
    by_cases ha : d ≤ stage T a
    · rw [show shade T d a = a from if_pos ha]
    have hh : ¬ e ≤ stage T a := by omega
    simp [shade,ha,hh]
  unfold reshadow pool state
  apply walk_congr
  intro a _ b _
  simp only [toll,hs,ite_self]

def nextCode (T c h m : ℕ) (R : State) :=
  fromState T (c+1) h m (reshadow T (c+1-h) R)

lemma next_eq (T c h m : ℕ) (w : List ℕ) :
    nextCode T c h m (state T (c-h) w) = encode T (c+1) h m w := by
  rw [← fromState_eq]
  funext i j
  apply Fin.ext
  simp only [nextCode,fromState,reshadow_pool (by omega : c-h ≤ c+1-h),pool]

def observe (T c h m : ℕ) (F : (ℕ → ℕ) → Code h m → ℝ) (R : State) :=
  F (readTail T c h R c) (nextCode T c h m R)

lemma observe_restrict (T c h m : ℕ) (F : (ℕ → ℕ) → Code h m → ℝ) (R : State) :
    observe T c h m F (restrictEdges c R) = observe T c h m F R := by
  unfold observe
  rw [read_restrict]
  have he : reshadow T (c+1-h) (restrictEdges c R) = reshadow T (c+1-h) R := by
    funext g k
    simp [reshadow,restrictEdges]
  rw [nextCode,nextCode,he]

def transferRow (T c : ℕ) (ws : List ℕ)
    (F : (ℕ → ℕ) → Code h ws.length → ℝ) (C : Code h ws.length) :=
  follow T c (through T c (mkOrder T ws)) (observe T c h ws.length F) (restore T c C)

def bandRow (T c h : ℕ) (w : List ℕ) := fun k => if k ≤ h then row T w c k else 0

lemma finalized (hc : h < c) (hu : 2*c ≤ T) {w : List ℕ} (ha : AdjOk T w) :
    readTail T c h (state T (c-h) (early T (c+1) w)) c = bandRow T c h w := by
  rw [← readTail_eq hc hu]
  funext k
  simp only [tailRows,bandRow,le_refl,true_and]
  split
  next hk =>
    by_cases hm : c+1 ≤ T/2
    · exact row_early hm (by omega) (by omega) ha
    have he : early T (c+1) w = w := by
      apply List.filter_eq_self.mpr
      intro a _
      simp only [decide_eq_true_eq,stage]
      omega
    rw [he]
  rfl

theorem row_transfer {ws : List ℕ} (hc : h < c) (hu : 2*c ≤ T)
    (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) (G : List ℕ → ℝ)
    (F : (ℕ → ℕ) → Code h ws.length → ℝ) :
    avg (validWords T ws) (fun w => F (bandRow T c h w)
      (encode T (c+1) h ws.length (early T (c+1) w)) * G (early T c w)) =
    avg (validWords T ws) (fun w => transferRow T c ws F
      (encode T c h ws.length (early T c w)) * G (early T c w)) := by
  refine Eq.trans ?_ ((batch_words hc hs hp hn G (observe T c h ws.length F)).trans ?_)
  · apply avg_congr
    intro w hw
    rw [observe,next_eq,finalized hc hu ((mem_validWords_iff T hs w).mp hw).2]
  apply avg_congr
  intro w hw
  have hm : (early T c w).length ≤ ws.length :=
    List.length_filter_le _ _ |>.trans_eq ((mem_validWords_iff T hs w).mp hw).1.length_eq
  have he : ∀ a ∈ early T c w, stage T a < c := by
    intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  unfold transferRow oneBatch
  rw [restore_eq hc hu hm he,follow_restrict _ _ _ (observe_restrict T c h _ F)]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.row_transfer
