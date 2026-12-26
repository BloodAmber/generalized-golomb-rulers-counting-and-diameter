import Counting.Complements.MatchSubtotal

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

lemma avg_center (hn : 0 < L.length) (f : WordTest) (m : ℝ) :
    avg L (fun w => f w - m) = avg L f - m := by
  unfold avg
  have e : (L.map (fun w => f w - m)).sum = (L.map f).sum - L.length * m := by
    clear hn
    induction L with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,
        Nat.cast_add,Nat.cast_one]; ring
  rw [e,sub_div,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']

lemma filtered_center (T b : ℕ) (f : WordTest) (m : ℝ)
    (hn : 0 < (passing T b L).length)
    (h : avg L (fun w => if (segSums w).count T ≤ b then f w - m else 0) ≤ 0) :
    avg (passing T b L) f ≤ m := by
  have e : (L.map (fun w => if (segSums w).count T ≤ b then f w - m else 0)).sum =
      ((passing T b L).map (fun w => f w - m)).sum := by
    clear hn h
    induction L with
    | nil => simp [passing]
    | cons a l ih =>
      unfold passing at *
      rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
      by_cases ha : (segSums a).count T ≤ b <;> simp [ha]
  have hl : 0 < L.length := hn.trans_le (List.length_filter_le _ _)
  unfold avg at h
  rw [e,div_le_iff₀ (Nat.cast_pos.mpr hl),zero_mul] at h
  rw [← sub_nonpos,← avg_center hn]
  exact div_nonpos_of_nonpos_of_nonneg h (by positivity)

lemma upper_rectangle (f : ℕ → ℝ) (hf : Monotone f) (m : ℝ) (x r b : ℕ) :
    (if r+x ≤ b then f x - m else 0) ≤
      (f x - m) * (if r ≤ b ∧ m ≤ f (b-r) then 1 else 0) := by
  split_ifs with hx hr hr
  · simp
  · have he := hf (show x ≤ b-r by omega)
    have hm : ¬ m ≤ f (b-r) := fun h => hr ⟨by omega,h⟩
    rw [mul_zero]
    linarith
  · have he := hf (show b-r ≤ x by omega)
    rw [mul_one]
    exact sub_nonneg.mpr (hr.2.trans he)
  · simp

theorem screened_dominance (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (b : ℕ) (hn : 0 < (passing T b (validWords T ws)).length)
    {S : Finset ℕ} (hr : S ⊆ Icc 1 (T/2)) (f : ℕ → ℝ) (hf : Monotone f) :
    avg (passing T b (validWords T ws)) (fun w => f (subtotal T S w)) ≤
    avg (validWords T ws) (fun w => f (subtotal T S w)) := by
  let R := Icc 1 (T/2) \ S
  let m := avg (validWords T ws) (fun w => f (subtotal T S w))
  let g := fun r : ℕ => if ws.count T+r ≤ b ∧ m ≤ f (b-(ws.count T+r)) then (1:ℝ) else 0
  have hl : 0 < (validWords T ws).length := hn.trans_le (List.length_filter_le _ _)
  have hu : S ∪ R = Icc 1 (T/2) := union_sdiff_of_subset hr
  have hd : Disjoint S R := disjoint_left.mpr (fun _ h g => (mem_sdiff.mp g).2 h)
  have e := subtotal_independent hs hp hl hd (by rw [hu]) (fun x => f x - m) g
  rw [avg_center hl,show avg (validWords T ws) (fun w => f (subtotal T S w)) = m from rfl,
    sub_self,zero_mul] at e
  apply filtered_center T b _ m hn
  refine le_trans ?_ e.le
  have he (w) (hw : w ∈ validWords T ws) :
      (segSums w).count T = ws.count T + subtotal T R w + subtotal T S w := by
    obtain ⟨p,a⟩ := (mem_validWords_iff T hs w).mp hw
    rw [distance (fun x hx => hp x (p.mem_iff.mp hx)) a,p.count_eq,← hu,sum_union hd]
    unfold subtotal hits
    omega
  rw [avg_congr (fun w hw => congrArg (fun d => if d ≤ b then f (subtotal T S w) - m else 0)
    (he w hw))]
  exact avg_mono_word (fun w => upper_rectangle f hf m _ _ _)
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.screened_dominance
