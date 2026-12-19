import Diameter.Sublinear.SublinearLevels

noncomputable section
namespace Sublinear.Settings
open Finset RulerWindowTV Real Classical
variable (s : Settings) {r m n gap N : ℕ} {η t : ℝ}

def weightedCutoff (q : ℝ) (n gap N : ℕ) (η t : ℝ) :=
  (gap:ℝ)+1+n*(1+η)*(q+2/(s.K:ℝ)^3)+t+n/(N:ℝ)

lemma level_witness (f : (Fin r → s.Letter) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf' : ∀ x, f x ≤ 1) (hN : 0 < N) (he : 0 < η)
    (w : Fin m → s.Letter)
    (h : s.weightedCutoff (s.average f) n gap N η t ≤ s.total f n w) :
    ∃ k : Fin N, (gap:ℝ)+1+n*(1+η)*(s.eventMass (s.level f N k.val)+2/(s.K:ℝ)^3)+t ≤
      s.score (s.level f N k.val) (range n) w := by
  by_contra! hh
  have hlt : ∀ k ∈ range N, s.score (s.level f N k) (range n) w <
      (gap:ℝ)+1+n*(1+η)*(s.eventMass (s.level f N k)+2/(s.K:ℝ)^3)+t :=
    fun k hk => hh ⟨k,mem_range.mp hk⟩
  have hx := sum_lt_sum_of_nonempty (show (range N).Nonempty from ⟨0,mem_range.mpr hN⟩) hlt
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,sum_add_distrib] at hx
  simp only [sum_const,card_range,nsmul_eq_mul] at hx
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  unfold weightedCutoff at h
  have h1 := mul_le_mul_of_nonneg_left h hn.le
  rw [mul_add (N:ℝ) _ ((n:ℝ)/N),mul_div_cancel₀ _ hn.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left (s.levels_mean f hf hf' N)
    (show 0 ≤ (n:ℝ)*(1+η) by positivity)
  linarith [s.levels_total f hf' N n w]

theorem bounded_tail (f : (Fin r → s.Letter) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hf' : ∀ x, f x ≤ 1) (hN : 0 < N) (he : 0 < η)
    (hn : n+r ≤ m+1) (hb : 0 < r+gap) (hg : 40*log s.K ≤ (gap:ℝ)) (t : ℝ) :
    ∑ w ∈ univ.filter (fun w : Fin m → s.Letter =>
      s.weightedCutoff (s.average f) n gap N η t ≤ s.total f n w),
      markovPathDist s.chain m w ≤
        N * (((r+gap:ℕ):ℝ)*exp (-(log (1+η)*t/((r+gap:ℕ):ℝ)))) := by
  let U (k : Fin N) := univ.filter (fun w : Fin m → s.Letter =>
    (gap:ℝ)+1+n*(1+η)*(s.eventMass (s.level f N k.val)+2/(s.K:ℝ)^3)+t ≤
      s.score (s.level f N k.val) (range n) w)
  have h : ∀ k : Fin N, ∑ w ∈ U k, markovPathDist s.chain m w ≤
      ((r+gap:ℕ):ℝ)*exp (-(log (1+η)*t/((r+gap:ℕ):ℝ))) :=
    fun k => s.all_windows (s.level f N k.val) n gap hn hb hg he t
  have hw : ∀ w ∈ univ.filter (fun w : Fin m → s.Letter =>
      s.weightedCutoff (s.average f) n gap N η t ≤ s.total f n w),
      markovPathDist s.chain m w ≠ 0 → ∃ k, w ∈ U k := by
    intro w hw _
    obtain ⟨k,hk⟩ := s.level_witness f hf hf' hN he w (mem_filter.mp hw).2
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  simpa only [Fintype.card_fin] using finite_union _ (isProb_markovPathDist s.chain m).nonneg _ U hw h

end Sublinear.Settings
#print axioms Sublinear.Settings.bounded_tail
