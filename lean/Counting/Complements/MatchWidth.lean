import Counting.Complements.MatchScreenMean

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i a b : ℕ} {A w : Word} {C : List Word}

private lemma layout_width (hu : 2*i ≤ T) (ha : ¬late T i a)
    (h : Layout T i a A C w) (hl : i ≤ (a::w).getLast (List.cons_ne_nil a w)) :
    C.length + w.countP (fun x => decide (x < i)) + (if a < i then 1 else 0) =
      w.countP (fun x => decide (T - i < x)) := by
  induction h with
  | nil a =>
    simp only [List.getLast_singleton] at hl
    simp only [List.length_nil, List.countP_nil, add_zero, zero_add]
    split_ifs <;> omega
  | @gap a b A L w C hb hr hL ht ih =>
    have hl' : i ≤ (b::w).getLast (List.cons_ne_nil b w) := by
      have he : (a::(L ++ b::w)).getLast (List.cons_ne_nil a _) =
          (b::w).getLast (List.cons_ne_nil b w) := by
        simp [List.cons_append]
      rwa [← he]
    have hih := ih hb hl'
    have hlo : L.countP (fun x => decide (x < i)) = 0 :=
      List.countP_eq_zero.mpr (fun x hx => by
        have := hL.1 x hx; unfold late at this; simp; omega)
    have hhi : L.countP (fun x => decide (T - i < x)) = 0 :=
      List.countP_eq_zero.mpr (fun x hx => by
        have := hL.1 x hx; unfold late at this; simp; omega)
    unfold room at hr
    simp only [List.length_cons, List.countP_append, List.countP_cons, hlo, hhi,
      decide_eq_true_eq]
    split_ifs at hih ⊢ <;> omega
  | @shut a b A w C hb hr hab ht ih =>
    have hl' : i ≤ (b::w).getLast (List.cons_ne_nil b w) := by
      simpa using hl
    have hih := ih hb hl'
    unfold room at hr
    unfold late at ha hb
    simp only [List.countP_cons, decide_eq_true_eq]
    split_ifs at hih ⊢ <;> omega

lemma width {K t i : ℕ} (hi : 0 < i) (hu : 2*i ≤ K+2) (u : Population K t) :
    (parts i u).length = 1+t+(i-1)*(K+2-i) := by
  rcases i with _ | j
  · omega
  have hl : j+1 ≤ ((K+4)::(u.val++[K+4])).getLast (List.cons_ne_nil _ _) := by
    have he : ((K+4)::(u.val++[K+4])).getLast (List.cons_ne_nil _ _) = K+4 := by
      simp [List.cons_append]
    rw [he]; omega
  have hw := layout_width hu (by unfold late; omega) (spec (j+1) u) hl
  have hp : u.val.Perm (gaps K t) :=
    ((mem_validWords_iff _ (sorted K t) _).mp (valid u)).1
  have h1 : u.val.countP (fun x => decide (x < j+1)) =
      (gaps K t).countP (fun x => decide (x < j+1)) := hp.countP_eq _
  have h2 : u.val.countP (fun x => decide (K+2-(j+1) < x)) =
      (gaps K t).countP (fun x => decide (K+1-j < x)) := by
    rw [show K+2-(j+1) = K+1-j by omega]
    exact hp.countP_eq _
  simp only [List.countP_append, List.countP_cons, List.countP_nil, decide_eq_true_eq,
    h1, h2] at hw
  have hlt : ¬(K+4 < j+1) := by omega
  have hgt : K+2-(j+1) < K+4 := by omega
  simp only [hlt, hgt, ↓reduceIte, add_zero] at hw
  have hr := rooms (K:=K) (j:=j) t (by omega)
  rw [show j+1-1 = j by omega, show K+2-(j+1) = K-j+1 by omega]
  omega

end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.width
