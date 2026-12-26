import Counting.Complements.MatchProjected
import Counting.Complements.MatchRectangle

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

open Real LastExit.BalancedDigraph RulerInterval.Pairs


def mixed (q : ℕ) : Fee := fun a b =>
  if (a=q ∧ b=q+1) ∨ (a=q+1 ∧ b=q) then 1 else 0

lemma mixed_zero {a : ℕ} {A : Word} (hi : 2*i ≤ T) (ha : ¬late T i a)
    (h : Layout T i a A L ws) :
    fixed (mixed (T-i)) T i a A +
      (L.map (fun l => inside (mixed (T-i)) (early T (i+1) l))).sum = 0 := by
  have he (l : Word) (hl : chunk T i l) :
      inside (mixed (T-i)) (early T (i+1) l) = 0 := by
    have hp : ∀ x ∈ early T (i+1) l, x ≤ T-i := by
      intro x hx
      have := chunk_early_mem hl hx
      omega
    generalize early T (i+1) l = u at *
    induction u with
    | nil => rfl
    | cons x u ih =>
      cases u with
      | nil => rfl
      | cons y u =>
        have hx := hp x (by simp)
        have hy := hp y (by simp)
        have hz : mixed (T-i) x y = 0 := by unfold mixed; split <;> omega
        have hh := ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))
        rw [inside,trail,hz,zero_add]
        exact hh
  induction h with
  | nil => simp [fixed]
  | gap hb hr hl _ ih =>
    rw [fixed,if_pos hr,List.map_cons,List.sum_cons,he _ hl,zero_add,zero_add]
    exact ih hb
  | @shut a b A w C hb hr _ _ ih =>
    have hz : mixed (T-i) a b = 0 := by
      unfold late at ha hb
      unfold mixed
      split <;> omega
    rw [fixed,if_neg hr,hz,zero_add]
    exact ih hb

lemma mixed_rim {a b : ℕ} (hi : 2*i ≤ T) (hr : room T i a b)
    (hl : ∀ x ∈ ws, late T i x) :
    rim (mixed (T-i)) a b (early T (i+1) ws) ≤
      rowCap (T+1-i) a b * ws.count (T-i) := by
  unfold room at hr
  have hp : ∀ x ∈ early T (i+1) ws, x ≤ T-i ∧ x ∈ ws := by
    intro x hx
    have hm := ((mem_early_succ_iff _ _ _ _).mp hx).1
    have := (hl x hm).2
    exact ⟨by omega,hm⟩
  generalize early T (i+1) ws = u at hp ⊢
  cases u with
  | nil => simp only [rim,mixed]; split <;> omega
  | cons x l =>
    have hx := hp x (by simp)
    have hy := hp _ (List.getLast_mem (show x::l ≠ [] by simp))
    have hc (z : ℕ) (hz : z ∈ ws) (he : z=T-i) : 0 < ws.count (T-i) :=
      List.count_pos_iff.mpr (he ▸ hz)
    simp only [rim,mixed,rowCap,add_mul]
    split_ifs <;> simp only [one_mul,zero_mul] <;>
      first | omega | have := hc _ hx.2 (by omega); omega | have := hc _ hy.2 (by omega); omega

def mixedCount (i : ℕ) (w : Population K t) : ℕ :=
  trail (mixed (K+2-i)) (K+4) (early (K+2) (i+1) w.val ++ [K+4])

theorem mixed_average (hi : 2*i ≤ K+2) :
    (𝔼 w : Population K t, (mixedCount i w : ℝ)) ≤
      𝔼 w : Population K t, rowTotal i w (rowCap (K+3-i)) *
        colTotal i w (fun l => l.count (K+2-i)) / (matrix i w).n := by
  have h := watch_law (mixedCount (K:=K) (t:=t) i) hi (fun z _ _ => (z:ℝ))
  refine h.le.trans (expect_le_expect fun w _ => ?_)
  have hz : projCore (mixed (K+2-i)) i i w = 0 :=
    mixed_zero hi (by unfold late; omega) (spec i w)
  have hw (σ : Shuffle (matrix i w).n) : watch (mixedCount i) i w σ =
      score (projRimMatrix (mixed (K+2-i)) i i w) σ := by
    exact (watch_proj_trail hi (mixed (K+2-i)) w σ).trans (by rw [hz,zero_add])
  simp only [hw,hz,zero_add,score,Nat.cast_sum,expect_sum_comm]
  let r := fun x => rowCap (K+3-i) (portAt i w x).1 (portAt i w x).2
  let c := fun y : Fin (matrix i w).n => ((parts i w).get y).count (K+2-i)
  calc
    _ ≤ ∑ x, 𝔼 y, (r x:ℝ) * c y := by
      apply sum_le_sum
      intro x _
      rw [entry_mean x (fun y => (projRimMatrix (mixed (K+2-i)) i i w x y:ℝ))]
      apply expect_le_expect
      intro y _
      have facts := port_facts (spec i w)
      have hr := facts.1 (portAt i w x) (List.get_mem _ _)
      have hl := facts.2 ((parts i w).get y) (List.get_mem _ _)
      exact_mod_cast mixed_rim hi hr hl
    _ = _ := by
      simp only [Fintype.expect_eq_sum_div_card,Fintype.card_fin,← sum_div,← mul_sum,← sum_mul]
      rfl

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.mixed_zero
#print axioms SlotMatch.Cut.mixed_rim
#print axioms SlotMatch.Cut.mixed_average
