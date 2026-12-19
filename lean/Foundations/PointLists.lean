import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Sort
import Foundations.ExactRuler
import Foundations.SegmentEnd

open Greedy ExactRuler
namespace Marks

def points (a : ℕ) (g : List ℕ) := a :: (prefixSums g).map (a + ·)

lemma step (a x : ℕ) (g : List ℕ) :
    points a (x::g) = a :: points (a+x) g := by
  simp [points,prefixSums,List.map_map,Function.comp_def,add_assoc]

def differences : List ℕ → List ℕ
  | [] => []
  | a::l => l.map (· - a) ++ differences l

lemma distances (a : ℕ) (g : List ℕ) :
    differences (points a g) = segSums g := by
  induction g generalizing a with
  | nil => simp [points,prefixSums,differences,segSums]
  | cons x g ih =>
    rw [step,differences,ih,segSums]
    simp [points,prefixSums,List.map_map,Function.comp_def,add_assoc]

lemma ordered (a : ℕ) (g : List ℕ) (hp : ∀ d ∈ g, 0 < d) :
    (points a g).Pairwise (· < ·) := by
  induction g generalizing a with
  | nil => simp [points,prefixSums]
  | cons x g ih =>
    rw [step,List.pairwise_cons]
    refine ⟨?_,ih _ (fun d hd => hp d (by simp [hd]))⟩
    have hx := hp x (by simp)
    intro b hb
    simp [points] at hb
    rcases hb with rfl | ⟨y,_,rfl⟩ <;> omega

lemma recover (a : ℕ) (l : List ℕ) (hs : (a::l).Pairwise (· < ·)) :
    ∃ g, (∀ d ∈ g, 0 < d) ∧ points a g = a::l := by
  induction l generalizing a with
  | nil => exact ⟨[],by simp,by simp [points,prefixSums]⟩
  | cons b l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hs
    have hab := h1 b (by simp)
    obtain ⟨g,hg,he⟩ := ih b h2
    refine ⟨(b-a)::g,?_,?_⟩
    · simpa using And.intro (Nat.sub_pos_of_lt hab) hg
    · rw [step,Nat.add_sub_of_le hab.le,he]

lemma unique (g h : List ℕ) {a b : ℕ} (he : points a g = points b h) : g = h := by
  induction g generalizing a b h with
  | nil =>
    cases h with
    | nil => rfl
    | cons x h => rw [step] at he; simp [points,prefixSums] at he
  | cons x g ih =>
    cases h with
    | nil => rw [step] at he; simp [points,prefixSums] at he
    | cons y h =>
      rw [step,step,List.cons.injEq] at he
      have h1 := ih _ he.2
      have h2 : a+x = b+y := (List.cons.inj he.2).1
      rw [h1,show x = y by omega]

lemma length_points (a : ℕ) (g : List ℕ) : (points a g).length = g.length+1 := by
  simp [points,prefixSums_length]

lemma last_point (a : ℕ) (g : List ℕ) :
    (points a g).getLast? = some (a+g.sum) := by
  induction g generalizing a with
  | nil => simp [points,prefixSums]
  | cons x g ih =>
    rw [step,List.sum_cons,← add_assoc,← ih]
    unfold points
    rfl

#print axioms distances
#print axioms recover
#print axioms unique

lemma reflect (g : List ℕ) :
    points 0 g.reverse = (points 0 g).reverse.map (g.sum - ·) := by
  induction g with
  | nil => simp [points,prefixSums]
  | cons x g ih =>
    have he : points 0 (g.reverse ++ [x]) = points 0 g.reverse ++ [g.sum+x] := by
      simp [points,Saturation.prefixSums_append_singleton]
    have ha : points x g = (points 0 g).map (x + ·) := by simp [points]
    rw [List.reverse_cons,he,ih,step,zero_add,ha,List.reverse_cons,
      ← List.map_reverse,List.map_append,List.map_map,List.sum_cons]
    simp [Function.comp_def,add_comm]
    intros; omega

#print axioms reflect
end Marks
