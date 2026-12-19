import Diameter.SublinearBounds.SublinearDoubleMean

noncomputable section
namespace Sublinear.Settings
open Finset Real RulerWindowTV Classical
variable (s : Settings) {m u gap : ℕ} {c η t : ℝ}

def doubleFailure (f : ℕ → ℕ) (w : Fin m → s.Letter) : Prop :=
  ∃ u ∈ Icc 1 s.K, f (s.K+u) < (Greedy.segSums (s.gaps w)).count (s.K+u)

lemma double_witness (f : ℕ → ℕ) (hK : 100 ≤ s.K) (hu : 1 ≤ u) (hk : u ≤ s.K)
    (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1)
    (hm : (m:ℝ) ≤ (1-4*η)*c*(s.K:ℝ)^(-s.δ)*s.Z)
    (hf : (1-η)*c*((s.K:ℝ)+u)^(1-s.δ) ≤ f (s.K+u))
    (hs : (gap:ℝ)+1+8*c ≤ t) (ht : t = η*c/2*(s.K:ℝ)^(1-s.δ))
    (w : Fin m → s.Letter) (hw : markovPathDist s.chain m w ≠ 0)
    (hbad : f (s.K+u) < (Greedy.segSums (s.gaps w)).count (s.K+u)) :
    w ∈ s.excessPaths (s.pairHit u) m gap η t ∪ s.excessPaths (s.tripleHit u) m gap η t := by
  have hd := s.double_mean hK hu hk hc he he' hm
  have hmix := s.mix_cost hc he he' hm
  have hpow := rpow_le_rpow (Nat.cast_nonneg s.K (α:=ℝ))
    (show (s.K:ℝ) ≤ (s.K:ℝ)+u by simp) (show 0 ≤ 1-s.δ by linarith [s.upperBound])
  have hsum : s.threshold (s.pairHit u) m gap η t + s.threshold (s.tripleHit u) m gap η t ≤
      f (s.K+u) := by
    unfold threshold
    linarith [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ η*c)]
  have hh : (f (s.K+u):ℝ) < (Greedy.segSums (s.gaps w)).count (s.K+u) :=
    Nat.cast_lt.mpr hbad
  rw [s.segment_count u hu hk w (s.path_adj w hw)] at hh
  simp only [mem_union,excessPaths,mem_filter,mem_univ,true_and,
    show m+1-2 = m-1 by omega,show m+1-3=m-2 by omega]
  by_contra! h
  linarith [h.1,h.2]

def tailCost (r gap : ℕ) (η t : ℝ) :=
  ((r+gap:ℕ):ℝ)*exp (-(log (1+η)*t/((r+gap:ℕ):ℝ)))

theorem double_tail (f : ℕ → ℕ) (hK : 100 ≤ s.K) (hm2 : 2 ≤ m)
    (hc : 0 < c) (he : 0 < η) (he' : 4*η ≤ 1)
    (hm : (m:ℝ) ≤ (1-4*η)*c*(s.K:ℝ)^(-s.δ)*s.Z)
    (hf : ∀ u ∈ Icc 1 s.K, (1-η)*c*((s.K:ℝ)+u)^(1-s.δ) ≤ f (s.K+u))
    (hg : 40*log s.K ≤ (gap:ℝ))
    (hs : (gap:ℝ)+1+8*c ≤ t) (ht : t = η*c/2*(s.K:ℝ)^(1-s.δ)) :
    ∑ w ∈ univ.filter (fun w : Fin m → s.Letter => s.doubleFailure f w),
      markovPathDist s.chain m w ≤
      s.K * (tailCost 2 gap η t + tailCost 3 gap η t) := by
  let U (u : ↥(Icc 1 s.K)) :=
    s.excessPaths (s.pairHit u.val) m gap η t ∪ s.excessPaths (s.tripleHit u.val) m gap η t
  have hp := (isProb_markovPathDist s.chain m).nonneg
  have hn : Fintype.card ↥(Icc 1 s.K) = s.K := by simp
  rw [← show (Fintype.card ↥(Icc 1 s.K):ℝ) = s.K by exact_mod_cast hn]
  apply finite_union _ hp _ U
  · intro w hw h
    obtain ⟨u,hu,hbad⟩ := (mem_filter.mp hw).2
    obtain ⟨hl,hr⟩ := mem_Icc.mp hu
    exact ⟨⟨u,hu⟩,s.double_witness f hK hl hr hc he he' hm (hf u hu) hs ht w h hbad⟩
  · intro u
    unfold U
    refine le_trans ?_ (add_le_add
      (s.excessPaths_tail (s.pairHit u.val) (by decide) (by omega : 2 ≤ m+1) gap hg he t)
      (s.excessPaths_tail (s.tripleHit u.val) (by decide) (by omega : 3 ≤ m+1) gap hg he t))
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg (fun w _ => hp w))

end Sublinear.Settings
#print axioms Sublinear.Settings.double_tail
