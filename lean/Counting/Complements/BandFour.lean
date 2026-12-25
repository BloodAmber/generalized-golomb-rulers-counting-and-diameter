import Counting.Complements.StageLaw
namespace ComplementPairs.Stage
open Adjacency

lemma four_mean {a b A B T : ℕ} (hab : a < b) (hb : 2*b < T) (ha : T ≤ a+A)
    (hh : A < B) (f : ℕ → ℕ → ℝ) :
    avg (validWords T [a,b,A,B]) (fun w => f (edges a A w + edges A a w)
      (edges b A w + edges A b w)) =
    (f 0 1 + f 1 0 + f 1 1) / 3 := by
  have hs : [a,b,A,B].Pairwise (· ≤ ·) := by simp; omega
  rw [← avg_labels hs]
  have h : mkOrder T [a,b,A,B] = [(b,1),(a,0),(A,2),(B,3)] := by
    have h1 : 2*a < T := by omega
    have h2 : 2*A ≥ T := by omega
    have h3 : 2*B ≥ T := by omega
    have he : b+A ≥ T := by omega
    simp [mkOrder,List.zipIdx_cons,List.filter_cons,h1,hb,h2,h3,
      not_lt.mpr h2,not_lt.mpr h3,not_le.mpr hb,not_le.mpr h1,mergeOrder,he,ha]
  rw [h]
  have h1 : ¬ a+b ≥ T := by omega
  have h2 : ¬ b+a ≥ T := by omega
  have h3 : b+A ≥ T := by omega
  have h4 : a+B ≥ T := by omega
  have h5 : b+B ≥ T := by omega
  have h6 : A+B ≥ T := by omega
  have h7 : A+a ≥ T := by omega
  have h8 : A+b ≥ T := by omega
  have h9 : B+a ≥ T := by omega
  have h10 : B+b ≥ T := by omega
  have h11 : B+A ≥ T := by omega
  have hab' : a ≠ b := by omega
  have haA : a ≠ A := by omega
  have hbA : b ≠ A := by omega
  have haB : a ≠ B := by omega
  have hbB : b ≠ B := by omega
  have hAB : A ≠ B := by omega
  simp [avg,buildValid,validInsertions,insertAll,adjOkItemB,adjOkB,List.filter_cons,
    h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,ha,edges,hab',hab'.symm,haA,haA.symm,
    hbA,hbA.symm,haB.symm,hbB.symm,hAB.symm]
  ring

end ComplementPairs.Stage
#print axioms ComplementPairs.Stage.four_mean
