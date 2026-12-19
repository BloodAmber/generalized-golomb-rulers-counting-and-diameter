import Diameter.Sublinear.SublinearGaps
import Diameter.SublinearBounds.SublinearMargin
noncomputable section
namespace Sublinear.Settings
open Finset Greedy Saturation

lemma prefix_short {K x y z d : ℕ} {l : List ℕ}
    (hx : x ≤ K) (hd : K < d) (hu : d ≤ 2*K)
    (ha : AdjSumGe (K+1) (x::y::z::l)) :
    (prefixSums (x::y::z::l)).count d =
      (if x+y=d then 1 else 0) + (if x+y+z=d then 1 else 0) := by
  have he : d ∉ (prefixSums l).map (fun a => x+(y+(z+a))) := by
    intro h
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp h
    cases l with
    | nil => simp [prefixSums] at ha'
    | cons b l =>
      have h1 := ha.1
      have h2 := ha.2.2.1
      simp only [prefixSums,List.mem_cons,List.mem_map] at ha'
      rcases ha' with h|⟨t,_,h⟩ <;> omega
  have hz := List.count_eq_zero.mpr he
  simp only [prefixSums,List.map_cons,List.map_map,Function.comp_def,List.count_cons,
    beq_iff_eq] at hz ⊢
  split_ifs <;> omega

variable (s : Settings) {m r : ℕ}

lemma score_cons (E : (Fin r → s.Letter) → Bool) (w : Fin (m+1) → s.Letter)
    (n : ℕ) :
    s.score E (range (n+1)) w =
      (if E (s.readWindow w 0 r) then 1 else 0) + s.score E (range n) (Fin.tail w) := by
  unfold score
  rw [sum_range_succ',add_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  have he : s.readWindow w (j+1) r = s.readWindow (Fin.tail w) j r := by
    funext i
    unfold readWindow
    split_ifs <;> try omega
    all_goals try rfl
    unfold Fin.tail
    congr 1
    exact Fin.ext (by simp; omega)
  rw [he]

theorem segment_count (u : ℕ) (hu : 1 ≤ u) (hk : u ≤ s.K)
    (w : Fin m → s.Letter) (ha : AdjSumGe (s.K+1) (s.gaps w)) :
    ((segSums (s.gaps w)).count (s.K+u):ℝ) =
      s.score (s.pairHit u) (range (m-1)) w +
      s.score (s.tripleHit u) (range (m-2)) w := by
  induction m with
  | zero => simp [gaps,segSums,score]
  | succ m ih =>
    have hx := (mem_Icc.mp (s.index (w 0))).2
    have htail : s.gaps w = (w 0).val :: s.gaps (Fin.tail w) := by
      rw [gaps,List.ofFn_succ]; rfl
    rw [htail] at ha ⊢
    have hat : AdjSumGe (s.K+1) (s.gaps (Fin.tail w)) := by
      cases h : s.gaps (Fin.tail w) with
      | nil => trivial
      | cons y l => rw [h] at ha; exact ha.2
    rw [segSums,List.count_append,Nat.cast_add,ih (Fin.tail w) hat]
    match m with
    | 0 =>
      simp [gaps,prefixSums,score,show (w 0).val ≠ s.K+u by omega]
    | 1 =>
      rw [show 1+1-1 = (0:ℕ)+1 by rfl,s.score_cons (s.pairHit u) w]
      simp [gaps,List.ofFn_succ,prefixSums,score,pairHit,readWindow,Fin.tail,
        List.count_cons,show (w 0).val ≠ s.K+u by omega]
    | n+2 =>
      have he : s.gaps (Fin.tail w) =
          (w 1).val :: (w 2).val :: s.gaps (Fin.tail (Fin.tail (Fin.tail w))) := by
        rw [gaps,List.ofFn_succ,List.ofFn_succ]; rfl
      rw [he] at ha
      rw [he,prefix_short hx (by omega) (by omega) ha,Nat.cast_add]
      simp only [Nat.add_sub_cancel,Nat.add_sub_cancel_right,Nat.succ_sub_succ_eq_sub,
        Nat.sub_zero]
      rw [s.score_cons (s.pairHit u) w,s.score_cons (s.tripleHit u) w]
      simp [pairHit,tripleHit,readWindow]
      rw [show (⟨2,by omega⟩ : Fin (n+2+1)) = 2 from Fin.ext (by simp)]
      ring

end Sublinear.Settings
#print axioms Sublinear.Settings.segment_count
