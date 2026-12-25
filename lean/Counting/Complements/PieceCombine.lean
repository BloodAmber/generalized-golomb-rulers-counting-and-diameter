import Counting.Complements.PieceAggregate

namespace Pieces
open Adjacency ComplementPairs.Stage Orientation Finset
noncomputable section
variable {T c h j k : ℕ} {w u v ws : List ℕ} {D E : Book h}

lemma mix_part (D E : Book h) :
    part true (blend D E) = part true D ∧ part false (blend D E) = part false E := by
  constructor <;> funext e <;> cases hs : side e.1 <;> simp [part,blend,hs]

lemma stock_part (T c h : ℕ) (w : List ℕ) (b : Bool) (z : ℕ) :
    stock (part b (book T c h w)) z = if color T c z = b then w.count z else 0 := by
  have hl := (spec (color T c) (top T c h) (bot T c h) w).2.2.1
  conv_rhs => rw [← stock_eq T c h w z]
  unfold stock book data
  rw [agg_part,agg_eq,agg_eq]
  generalize (encode (color T c) (top T c h) (bot T c h) w).2 = m at *
  induction m with
  | nil => simp
  | cons a m ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp hl
    simp only [List.map_cons,List.sum_cons,ih ht]
    by_cases hz : z ∈ a.2
    · rw [ha.color z hz]
      split <;> simp
    simp [List.count_eq_zero_of_not_mem hz]

lemma mix_perm (hu : u.Perm ws) (hv : v.Perm ws)
    (hw : book T c h w = blend (book T c h u) (book T c h v)) : w.Perm ws := by
  apply List.perm_iff_count.mpr
  intro z
  rw [← stock_eq T c h w z,hw]
  unfold stock
  rw [split_agg,(mix_part _ _).1,(mix_part _ _).2]
  change stock _ z + stock _ z = _
  rw [stock_part,stock_part,hu.count_eq,hv.count_eq]
  cases color T c z <;> simp

lemma mix_all {P : Piece h → Prop} (hD : ∀ e, ∀ l ∈ D e, P (e,l))
    (hE : ∀ e, ∀ l ∈ E e, P (e,l)) : ∀ e, ∀ l ∈ blend D E e, P (e,l) := by
  intro e
  unfold blend
  split
  · exact hD e
  exact hE e

lemma mix_legal (hc : h < c) (hu : AdjOk T u) (hv : AdjOk T v)
    (hw : book T c h w = blend (book T c h u) (book T c h v)) : AdjOk T w := by
  rw [← legal_eq hc w,hw]
  exact mix_all ((legal_eq hc u).mpr hu) ((legal_eq hc v).mpr hv)

lemma score_part_zero (hc : h < c) (hu : 2*c ≤ T) (hk : k ≤ h) (ha : AdjOk T w)
    (b : Bool) (hj : if b then c ≤ j ∧ j ≠ T/2 else j < c) :
    score T c (part b (book T c h w)) j k = 0 := by
  have hl := (spec (color T c) (top T c h) (bot T c h) w).2.2.1
  have hg := (word_total hk hc w j).1.mpr ha
  unfold score book data
  rw [agg_part,agg_eq]
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨a,hm,rfl⟩ := List.mem_map.mp hn
  have ht := charge_support (j:=j) hu (hk.trans_lt hc) (hg a hm) (hl a hm)
  split
  next he =>
    cases b
    · exact ht.2 he hj
    exact ht.1 he hj.1 hj.2
  rfl

def earlyCells (T c h : ℕ) (w : List ℕ) (i k : ℕ) :=
  if i < c ∧ k ≤ h then row T w i k else 0

lemma early_score (hc : h < c) (hu : 2*c ≤ T) (ha : AdjOk T w) (j k : ℕ) :
    earlyCells T c h w j k =
      if j < c ∧ k ≤ h then score T c (part true (book T c h w)) j k else 0 := by
  unfold earlyCells
  split
  next he =>
    have hz := score_part_zero hc hu he.2 ha false (j:=j) he.1
    rw [← score_eq hc he.2 ha]
    unfold score at *
    rw [split_agg,hz,add_zero]
  rfl

lemma late_score (hc : h < c) (hu : 2*c ≤ T) (ha : AdjOk T w) (hj : c ≤ j) (hk : k ≤ h) :
    row T w j k = score T c (part false (book T c h w)) j k +
      if j = T/2 then score T c (part true (book T c h w)) (T/2) k else 0 := by
  rw [← score_eq hc hk ha]
  unfold score
  rw [split_agg,add_comm]
  split
  next he => rw [he]
  next he => rw [show agg _ _ = 0 from score_part_zero hc hu hk ha true (j:=j) ⟨hj,he⟩]

end
end Pieces
#print axioms Pieces.mix_perm
#print axioms Pieces.mix_legal
#print axioms Pieces.early_score
#print axioms Pieces.late_score
