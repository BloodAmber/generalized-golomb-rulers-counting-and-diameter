import Counting.Complements.StageAction

namespace ComplementPairs.Stage
open Adjacency
noncomputable section

abbrev Table := Bool → Bool → ℝ

def delta (i b : ℕ) (f : Table) := charge i b
  (f true false - f false false) (f false true - f false false)
  (f true true - f true false - f false true + f false false)

lemma live {a c T i b : ℕ} (hi : 0 < i) (hl : 2*i<T)
    (ha : free T a) (hc : free T c) (f : Table) :
    f (decide (a=b)) (decide (c=b)) - f false false = delta i b f a c := by
  unfold free at ha hc
  have hn : a ≠ i := by omega
  have hm : c ≠ i := by omega
  unfold delta charge atom
  simp only [hn,hm,false_and,and_false,if_false]
  by_cases h1 : a=b <;> by_cases h2 : c=b <;>
    simp only [hn,hm,h1,h2,false_and,and_false,and_true,true_and,if_false,if_true,
      decide_true,decide_false] <;> ring

lemma dead {a c T i b : ℕ} (hi : 0 < i) (hl : 2*i<T) (hb : b=T-i)
    (ha : stage T a ≤ i) (hc : stage T c ≤ i)
    (hadj : a=0 ∨ c=0 ∨ a+c ≥ T) (h : ¬(free T a ∧ free T c))
    (f : Table) : delta i b f a c = 0 := by
  unfold stage at ha hc
  unfold free at h
  have he : a=b → c=i := by omega
  have hf : c=b → a=i := by omega
  have hg : b ≠ i := by omega
  unfold delta charge atom
  by_cases h1 : a=b
  · simp [h1,he h1,hg,hg.symm]
  by_cases h2 : c=b
  · simp [h2,hf h2,hg,hg.symm]
  simp [h1,h2]

lemma filter_sum {α : Type} (l : List α) (P : α → Bool) (F : α → ℝ) (c : ℝ) :
    ((l.filter P).map F).sum =
      ((l.filter P).length:ℝ)*c + (l.map fun w => if P w then F w-c else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : P a <;> simp [List.filter_cons,h,ih]
    ring

def step (i x B D : ℕ) (F : Test) : Test := fun p q z =>
  let f := act i x F p q z
  (D * f false false + (((B:ℝ)-q)*(f true false-f false false) +
    ((B:ℝ)-p)*(f false true-f false false) +
    z*(f true true-f true false-f false true+f false false))) / D

end
end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.live
#print axioms ComplementPairs.Stage.dead
#print axioms ComplementPairs.Stage.filter_sum
