import Counting.Complements.SignedGraph

namespace SignedCover
open Greedy Adjacency

def cap (B x : ℕ) := min B x

lemma cap_add (B x : ℕ) (l : Gaps) :
    ((l.map (x + ·)).map (cap B)) =
    (l.map (cap B)).map (fun y => cap B (cap B x + y)) := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,cap]
  omega

lemma cap_prefix (B : ℕ) (w : Gaps) :
    (prefixSums (w.map (cap B))).map (cap B) = (prefixSums w).map (cap B) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.map_cons,prefixSums,cap_add,ih,cap,min_self,← min_assoc]

lemma cap_segments (B : ℕ) (w : Gaps) :
    (segSums (w.map (cap B))).map (cap B) = (segSums w).map (cap B) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have h := cap_prefix B (x::w)
    rw [List.map_cons] at h
    rw [List.map_cons,segSums,segSums,List.map_append,List.map_append,h,ih]

lemma count_cap {d B : ℕ} (hd : d < B) (w : Gaps) :
    (w.map (cap B)).count d = w.count d := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have e : cap B x = d ↔ x = d := by unfold cap; omega
    simp [List.count_cons,e,ih]

theorem cap_band (T h : ℕ) (w : Gaps) :
    band T h (w.map (cap (T+h+1))) = band T h w := by
  funext k
  unfold band
  have hd : T+k.val < T+h+1 := by omega
  rw [← count_cap hd,cap_segments,count_cap hd]

theorem cap_adj {T B : ℕ} (ht : T ≤ B) (w : Gaps) :
    adjOkB T (w.map (cap B)) = adjOkB T w := by
  match w with
  | [] | [_] => rfl
  | x::y::w =>
    have h := cap_adj ht (y::w)
    have e : cap B x + cap B y ≥ T ↔ x+y ≥ T := by unfold cap; omega
    simp only [List.map_cons] at h ⊢
    rw [adjOkB,adjOkB,h]
    simp [e]

theorem blank_factor {T h : ℕ} {ws : Gaps} (hs : ws.Pairwise (· ≤ ·))
    (P : Bin h → Bool) :
    let ys := ws.map (cap (T+h+1))
    (((validWords T ws).filter (P ∘ band T h)).length : ℤ) * multiplicityFact ws =
    (((validWords T ys).filter (P ∘ band T h)).length : ℤ) * multiplicityFact ys := by
  by_cases hn : ws = []
  · subst ws; rfl
  let B := T+h+1
  have hs' : (ws.map (cap B)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (hs.imp (by intro x y hxy; unfold cap; omega))
  dsimp only
  rw [← word_count _ hs hn,← word_count _ hs' (by simp [hn]),sentinel _ hn,
    sentinel _ (by simp [hn]),← List.map_permutations,List.map_map]
  congr 1
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_apply,cap_adj (show T ≤ B by unfold B; omega),B,cap_band]

/-- Merge the very large letters before forming blocks. The sentinel is
distinguished, so it is not included in either multiplicity factorial. -/
theorem capped_graph {T h : ℕ} {ws : Gaps} (hs : ws.Pairwise (· ≤ ·))
    (hp : ∀ x ∈ ws, 0 < x) (hh : 2*h < T)
    (hl : ∃ x ∈ ws, Pieces.color T (h+1) x = false) (P : Bin h → Bool) :
    let ys := ws.map (cap (T+h+1))
    (∑ q ∈ classes (Pieces.color T (h+1)) ys, graphMass T ys P q) *
      multiplicityFact ys =
    (((validWords T ws).filter (P ∘ band T h)).length : ℤ) * multiplicityFact ws := by
  let ys := ws.map (cap (T+h+1))
  have hs' : ys.Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (hs.imp (by intro x y hxy; unfold cap; omega))
  have hp' : ∀ x ∈ ys, 0 < x := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := hp y hy
    unfold cap
    omega
  have hl' : ∃ x ∈ ys, Pieces.color T (h+1) x = false := by
    obtain ⟨x,hx,he⟩ := hl
    refine ⟨x,List.mem_map.mpr ⟨x,hx,?_⟩,he⟩
    simp only [Pieces.color,ComplementPairs.Stage.stage,decide_eq_false_iff_not] at he
    unfold cap
    omega
  exact (congrArg (fun x : ℤ => x * multiplicityFact ys)
    (graph_histogram hs' hp' hh hl' P)).trans (blank_factor hs P).symm

end SignedCover
#print axioms SignedCover.cap_band
#print axioms SignedCover.blank_factor
#print axioms SignedCover.capped_graph
