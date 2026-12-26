import Counting.Complements.MatchRecord

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

def blankTest (T i : ℕ) : Test := fun p q _ =>
  (0:ℝ)^p * (0:ℝ)^(if 2*i=T then 0 else q)

lemma average_difference (L : List (List ℕ)) (f g : WordTest) (m : ℝ) :
    avg L (fun w => f w - m * g w) = avg L f - m * avg L g := by
  unfold avg
  have h : (L.map (fun w => f w - m * g w)).sum = (L.map f).sum - m * (L.map g).sum := by
    induction L with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; ring
  rw [h,sub_div,mul_div_assoc]

lemma gate_ineq {x r b : ℕ} {f m : ℝ} (hf : 0 ≤ f) (hm : 0 ≤ m) :
    (if r+x ≤ b then f-m else 0) ≤
      (f-m*(0:ℝ)^x)*(if r ≤ b then 1 else 0) := by
  by_cases h : x=0
  · simp [h]
  rw [zero_pow h]
  split_ifs <;> first | omega | simp <;> linarith

theorem record_screen (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (b : ℕ) (hn : 0 < (passing T b (validWords T ws)).length)
    (hi : 0 < i) (hu : 2*i ≤ T) (F : Test) (hf : ∀ p q z, 0 ≤ F p q z)
    {m : ℝ} (hm : 0 ≤ m)
    (h : value T i (mkOrder T ws) F ≤ m * runPGF T i ws 0 0) :
    avg (passing T b (validWords T ws)) (record T i F) ≤ m := by
  let R := (Icc 1 (T/2)).erase i
  let H : Test := fun p q z => F p q z - m * blankTest T i p q z
  let g := fun r : ℕ => if ws.count T+r ≤ b then (1:ℝ) else 0
  have hl : 0 < (validWords T ws).length := hn.trans_le (List.length_filter_le _ _)
  have hn' : avg (validWords T ws) (record T i H) ≤ 0 := by
    change avg _ (fun w => record T i F w - m * record T i (blankTest T i) w) ≤ 0
    rw [average_difference,record_one hs hp hl hi hu,record_one hs hp hl hi hu,
      sub_nonpos]
    rw [← run_value hs hl hi hu] at h
    exact h
  have hg : 0 ≤ avg (validWords T ws) (fun w => g (subtotal T R w)) := by
    unfold avg
    apply div_nonneg _ (by positivity)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    unfold g
    split <;> norm_num
  have e := record_outside hs hp hl hi hu (S:=R) (erase_subset _ _) (not_mem_erase _ _) H g
  apply filtered_center T b _ m hn
  refine le_trans ?_ (e.le.trans (mul_nonpos_of_nonpos_of_nonneg hn' hg))
  have he (w) (hw : w ∈ validWords T ws) :
      (segSums w).count T = ws.count T + subtotal T R w + hits T i w := by
    obtain ⟨p,a⟩ := (mem_validWords_iff T hs w).mp hw
    rw [distance (fun x hx => hp x (p.mem_iff.mp hx)) a,p.count_eq,add_assoc]
    exact congrArg (ws.count T + ·) (sum_erase_add _ (fun j => hits T j w)
      (mem_Icc.mpr (by omega : 1 ≤ i ∧ i ≤ T/2))).symm
  rw [avg_congr (fun w hw => congrArg
    (fun d => if d ≤ b then record T i F w - m else 0) (he w hw))]
  apply avg_mono_word
  intro w
  have he' : record T i H w = record T i F w - m * (0:ℝ)^hits T i w := by
    simp only [H,record,hits,blankTest,pow_add]
  rw [he']
  exact gate_ineq (hf _ _ _) hm
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.record_screen
