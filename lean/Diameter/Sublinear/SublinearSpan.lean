import Diameter.SublinearBounds.SublinearAllDistances

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV RulerMixing Real
variable (s : Settings) {m : ℕ}

def unitGap (x : Fin 1 → s.Letter) := ((x 0).val:ℝ)/s.K

def firstMoment := ∑ i : s.Letter, (i.val:ℝ)*s.H i

theorem gap_mean : s.average s.unitGap = s.firstMoment / s.Z / s.K := by
  unfold average firstMoment
  rw [s.sum_last (n:=0),Fintype.sum_unique,sum_div,sum_div]
  apply sum_congr rfl
  intro i _
  let w : Fin 1 → s.Letter := Fin.snoc (default : Fin 0 → s.Letter) i
  have hw : w 0 = i := Fin.snoc_last _ _
  change s.π (w 0) * 1 * ((w 0).val / (s.K:ℝ)) = _
  rw [hw,Settings.π]; ring

lemma gap_total (w : Fin m → s.Letter) :
    s.total s.unitGap m w = ((s.gaps w).sum:ℝ)/s.K := by
  rw [total,gaps,List.sum_ofFn,Nat.cast_sum,sum_div]
  symm
  apply sum_bij (fun j _ => j.val)
  · intro j _; exact mem_range.mpr j.isLt
  · intro i _ j _ h; exact Fin.ext h
  · intro j hj; exact ⟨⟨j,mem_range.mp hj⟩,mem_univ _,rfl⟩
  · intro j _
    simp [unitGap,readWindow,j.isLt]

theorem span_tail (gap : ℕ) (hg : 40*log s.K ≤ (gap:ℝ)) {η : ℝ} (he : 0 < η)
    (t : ℝ) (m : ℕ) :
    ∑ w ∈ univ.filter (fun w : Fin m → s.Letter =>
      s.K * s.weightedCutoff (s.firstMoment / s.Z / s.K) m gap s.K η t ≤
        ((s.gaps w).sum:ℝ)), markovPathDist s.chain m w ≤
        s.K * (((1+gap:ℕ):ℝ)*exp (-(log (1+η)*t/((1+gap:ℕ):ℝ)))) := by
  have hk : (0:ℝ) < s.K := Nat.cast_pos.mpr s.size
  refine le_trans ?_ (s.bounded_tail s.unitGap (fun x => by unfold unitGap; positivity)
    (fun x => (div_le_one hk).mpr (Nat.cast_le.mpr (mem_Icc.mp (s.index (x 0))).2))
    s.size he (by omega : m+1 ≤ m+1) (by omega) hg t)
  apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => (isProb_markovPathDist s.chain m).nonneg w)
  intro w hw
  rw [mem_filter,gap_mean,gap_total,le_div_iff₀ hk,mul_comm]
  exact mem_filter.mp hw

open Greedy Saturation ExactRuler

lemma seg_prefix (g l : List ℕ) (d : ℕ) :
    (segSums g).count d ≤ (segSums (g++l)).count d := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [← List.append_assoc,(segSums_append_singleton_perm _ _).count_eq,List.count_append]
    omega

lemma take_valid {g : List ℕ} {f : ℕ → ℕ} {j : ℕ}
    (hv : Valid f m g) (hj : j ≤ m) : Valid f j (g.take j) ∧ (g.take j).sum ≤ g.sum := by
  refine ⟨⟨fun d hd => hv.1 d (List.mem_of_mem_take hd),?_,fun d => ?_⟩,?_⟩
  · rw [List.length_take,hv.2.1,min_eq_left hj]
  · simpa only [List.take_append_drop] using
      (seg_prefix (g.take j) (g.drop j) d).trans (by rw [List.take_append_drop]; exact hv.2.2 d)
  · have h := congrArg List.sum (List.take_append_drop j g)
    rw [List.sum_append] at h
    omega

end Sublinear.Settings
#print axioms Sublinear.Settings.take_valid
#print axioms Sublinear.Settings.span_tail
