import Counting.Complements.BandEdit

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

abbrev Cost := ℕ → ℕ → ℝ
abbrev State := Cost → Cost → ℝ

def shade (T c a : ℕ) := if c ≤ stage T a then a else 0

def toll (T c : ℕ) (g k : Cost) (a b : ℕ) : ℝ := by
  classical
  exact (if free T a ∧ free T b then g (shade T c a) (shade T c b) else 0) +
    (if c ≤ stage T a ∧ c ≤ stage T b then k a b else 0)

def state (T c : ℕ) (w : List ℕ) : State := fun g k => walk (toll T c g k) 0 w

def change (T x : ℕ) (R : State) (a b : ℕ) : State := by
  classical
  exact fun g k => R g k - g a b + (if free T x then g a x + g x b else 0) +
    (if a ≠ 0 then k a x else 0) + (if b ≠ 0 then k x b else 0) -
    (if a ≠ 0 ∧ b ≠ 0 then k a b else 0)

lemma shade_ne {T c a : ℕ} (hc : 0 < c) : shade T c a ≠ 0 ↔ c ≤ stage T a := by
  unfold shade stage
  split <;> omega

lemma shade_toll {T c a b : ℕ} (hc : 0 < c) (k : Cost) :
    (if c ≤ stage T a ∧ c ≤ stage T b then k a b else 0) =
    (if shade T c a ≠ 0 ∧ shade T c b ≠ 0 then k (shade T c a) (shade T c b) else 0) := by
  simp only [shade_ne hc]
  split
  next h => simp [shade,h.1,h.2]
  rfl

lemma state_edit {T c x : ℕ} (hc : 0 < c) (hx : c ≤ stage T x) (s t : List ℕ)
    (ha : free T (s.getLast?.getD 0)) (hb : free T (t.head?.getD 0)) :
    state T c (s++x::t) = change T x (state T c (s++t))
      (shade T c (s.getLast?.getD 0)) (shade T c (t.head?.getD 0)) := by
  classical
  funext g k
  let a := s.getLast?.getD 0
  let b := t.head?.getD 0
  have h := walk_edit (toll T c g k) 0 x s t
  have hs : shade T c x = x := if_pos hx
  have hn := (shade_ne hc).mpr hx
  simp only [toll,ha,hb,true_and,and_true,if_true] at h
  rw [shade_toll hc k (a:=a) (b:=b),shade_toll hc k (a:=a) (b:=x),
    shade_toll hc k (a:=x) (b:=b)] at h
  rw [hs] at hn
  simp only [hn,and_true,true_and,hs,a,b] at h
  simp only [and_iff_left hn, and_iff_right hn] at h
  unfold change state
  by_cases hh : free T x <;> simp only [hh, if_true,if_false] at h ⊢ <;> linarith only [h]

lemma state_edges {T c u v : ℕ} (hc : 0 < c) (hu : c ≤ stage T u) (hv : c ≤ stage T v)
    (w : List ℕ) : state T c w (fun _ _ => 0) (atom u v) = (edges u v w : ℝ) := by
  have ht : toll T c (fun _ _ => 0) (atom u v) = atom u v := by
    funext a b
    simp only [toll,ite_self,zero_add]
    split
    · rfl
    next hh =>
      exact (if_neg (fun h : a=u ∧ b=v => hh (by rw [h.1,h.2]; exact ⟨hu,hv⟩))).symm
  unfold stage at hu hv
  unfold state
  rw [ht,walk_atom,strip _ _ _ (by omega) (by omega)]

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.shade_ne
#print axioms ComplementPairs.Stage.shade_toll
#print axioms ComplementPairs.Stage.state_edit
#print axioms ComplementPairs.Stage.state_edges
