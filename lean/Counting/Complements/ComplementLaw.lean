import Counting.Complements.LabelJoint
import Diameter.Rejection.FilterLabels
namespace ComplementPairs
open Adjacency Finset Classical
noncomputable section

def outcome (T : ℕ) (S : Finset ℕ) (k : ℕ → ℕ) (w : List ℕ) :=
  decide (∀ i ∈ S, pairs T i w = k i)

lemma event_sum (T : ℕ) (S : Finset ℕ) (k : ℕ → ℕ) (L : List (List Item)) :
    (L.map (event T S k)).sum =
      ((L.filter (fun p => outcome T S k (p.map Prod.fst))).length:ℝ) := by
  induction L with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    simp only [outcome,event,score,decide_eq_true_eq]
    split <;> simp [add_comm]

lemma joint_perm {w v : List ℕ} (hp : w.Perm v) (T : ℕ) (S : Finset ℕ) (k : ℕ → ℕ) :
    joint T w S k = joint T v S k := by
  apply prod_congr rfl
  intro i hi
  simp only [marginal,pool,compatCount,hp.countP_eq,hp.count_eq]

theorem joint_count (T : ℕ) {S : Finset ℕ} (hS : ∀ i ∈ S, 2*i<T)
    {w : List ℕ} (hw : w.Pairwise (· ≤ ·)) (k : ℕ → ℕ) :
    (((validWords T w).filter (outcome T S k)).length:ℝ) =
      (validWords T w).length * joint T w S k := by
  have hp : ((mkOrder T w).map Prod.fst).Perm w := by
    simpa only [map_fst_zipIdx] using (mkOrder_perm T w).map Prod.fst
  have h := labelled_joint hS (mkOrder T w) (validOrder_mkOrder T hw) (Sharpness.low_order T hw) k
  rw [joint_perm hp] at h
  change ((validPerms T w).map (event T S k)).sum = (validPerms T w).length * joint T w S k at h
  have hl : (validPerms T w).length = (validWords T w).length*multiplicityFact w :=
    (labelled_count_eq_adjProduct T hw).trans (unlabelled_count_mul_eq_adjProduct T hw).symm
  rw [event_sum,Sharpness.filter_labels T hw,hl,Nat.cast_mul,Nat.cast_mul] at h
  apply mul_right_cancel₀ (show (multiplicityFact w:ℝ) ≠ 0 from
    (Nat.cast_pos.mpr (multiplicityFact_pos w)).ne')
  rw [h]
  ring

/-- Exact joint mass for any collection of directed complementary pairs. -/
theorem joint_law (T : ℕ) {S : Finset ℕ} (hS : ∀ i ∈ S, 2*i<T)
    {w : List ℕ} (hw : w.Pairwise (· ≤ ·)) (hn : 0 < (validWords T w).length) (k : ℕ → ℕ) :
    (((validWords T w).filter (outcome T S k)).length:ℝ) / (validWords T w).length =
      ∏ i ∈ S, draw (pool T w i) (w.count (T-i)) (w.count i) (k i) := by
  rw [joint_count T hS hw, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']
  rfl

end
end ComplementPairs
#print axioms ComplementPairs.joint_law
#print axioms ComplementPairs.joint_count
