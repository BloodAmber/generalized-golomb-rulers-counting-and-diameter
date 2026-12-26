import Counting.Complements.BandPolynomial
import Counting.Complements.MatchCost

namespace SlotMatch
open Finset Equiv
open scoped BigOperators
noncomputable section

open Adjacency Greedy ComplementPairs.Stage ComplementPairs.Stage.Threshold
namespace Cut
variable {T i K t : ℕ} {ws : List ℕ} {L : List (List ℕ)}

lemma test_weighted (L : List (List ℕ)) (n : List ℕ → ℕ) (f : WordTest) (g : ℕ → ℝ) :
    test g (weightedLaw L n f) = avg L (fun w => f w * g (n w)) := by
  unfold weightedLaw avg
  rw [scale_test,inv_mul_eq_div]
  congr 1
  induction L with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.sum_cons,map_add,mono_test,ih,List.map_cons,List.sum_cons]

lemma lift_powers (X : List ℕ → ℕ) (f : WordTest)
    (h : ∀ z : ℝ, avg L (fun w => f w * z ^ X w) =
      avg L f * avg L (fun w => z ^ X w)) (g : ℕ → ℝ) :
    avg L (fun w => f w * g (X w)) = avg L f * avg L (fun w => g (X w)) := by
  have e : weightedLaw L X f = Polynomial.C (avg L f) * weightedLaw L X (fun _ => 1) := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_mul,Polynomial.eval_C,weighted_eval,one_mul,h z]
  rw [← test_weighted,e,scale_test,test_weighted]
  simp only [one_mul]

def hits (T i : ℕ) (w : List ℕ) :=
  edges i (T-i) w + if 2*i=T then 0 else edges (T-i) i w

def subtotal (T : ℕ) (S : Finset ℕ) (w : List ℕ) := ∑ i ∈ S, hits T i w

lemma subtotal_powers (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) {S : Finset ℕ} (hr : S ⊆ Icc 1 (T/2))
    (z : ℕ → ℝ) :
    avg (validWords T ws) (fun w => ∏ i ∈ S, z i ^ hits T i w) =
      ∏ i ∈ S, avg (validWords T ws) (fun w => z i ^ hits T i w) := by
  exact bidirectional hs hp hn (S:=S) (fun i hi => by
    have := mem_Icc.mp (hr hi)
    omega) (fun i p q => z i ^ (p + if 2*i=T then 0 else q))

theorem subtotal_independent (hs : ws.Pairwise (· ≤ ·)) (hp : ∀ y ∈ ws, 0 < y)
    (hn : 0 < (validWords T ws).length) {S R : Finset ℕ} (hd : Disjoint S R)
    (hr : S ∪ R ⊆ Icc 1 (T/2)) (f g : ℕ → ℝ) :
    avg (validWords T ws) (fun w => f (subtotal T S w) * g (subtotal T R w)) =
      avg (validWords T ws) (fun w => f (subtotal T S w)) *
      avg (validWords T ws) (fun w => g (subtotal T R w)) := by
  apply lift_powers (subtotal T R) (fun w => f (subtotal T S w)) _ g
  intro y
  simp only [mul_comm _ (y ^ _),mul_comm _ (avg _ (fun w => y ^ _))]
  apply lift_powers (subtotal T S) (fun w => y ^ subtotal T R w) _ f
  intro x
  have e := subtotal_powers hs hp hn hr (fun i => if i ∈ S then x else y)
  have hR (i) (hi : i ∈ R) : i ∉ S := fun h => disjoint_left.mp hd h hi
  simp only [prod_union hd] at e
  have hx := subtotal_powers hs hp hn (subset_union_left.trans hr) (fun _ => x)
  have hy := subtotal_powers hs hp hn (subset_union_right.trans hr) (fun _ => y)
  simp only [subtotal,← prod_pow_eq_pow_sum,hx,hy]
  simp only [mul_comm (∏ _ ∈ R, _),mul_comm (∏ _ ∈ R, _) (∏ _ ∈ S, _)]
  simpa +contextual [hR] using e
end Cut

end
end SlotMatch
#print axioms SlotMatch.Cut.subtotal_independent
