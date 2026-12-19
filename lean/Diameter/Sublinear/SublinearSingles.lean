import Diameter.Sublinear.SublinearGaps

noncomputable section
namespace Sublinear
open Finset RulerWindowTV Greedy Real
open scoped Classical

lemma finite_union {A B : Type} [Fintype A] [Fintype B] (p : A → ℝ) (hp : ∀ w, 0 ≤ p w)
    (T : Finset A) (U : B → Finset A) {c : ℝ}
    (h : ∀ w ∈ T, p w ≠ 0 → ∃ i, w ∈ U i)
    (hb : ∀ i, ∑ w ∈ U i, p w ≤ c) :
    ∑ w ∈ T, p w ≤ Fintype.card B * c := by
  calc
    _ ≤ ∑ w ∈ T, ∑ i, if w ∈ U i then p w else 0 := by
      apply sum_le_sum
      intro w hw
      have hn (i : B) (_ : i ∈ univ) : 0 ≤ if w ∈ U i then p w else 0 := by
        split <;> first | exact hp w | exact le_rfl
      by_cases hz : p w = 0
      · rw [hz]
        simp
      obtain ⟨i,hi⟩ := h w hw hz
      simpa only [if_pos hi] using single_le_sum hn (mem_univ i)
    _ ≤ ∑ _i : B, c := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [← sum_filter]
      exact (sum_le_sum_of_subset_of_nonneg (fun w hw => (mem_filter.mp hw).2)
        (fun w _ _ => hp w)).trans (hb i)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ]

namespace Settings
variable (s : Settings) {m : ℕ}

def shortFailure (f : ℕ → ℕ) (w : Fin m → s.Letter) : Prop :=
  ∃ d ∈ Icc 1 s.K, f d < (segSums (s.gaps w)).count d

lemma short_witness (f : ℕ → ℕ) (w : Fin m → s.Letter)
    (h : s.shortFailure f w) (hw : markovPathDist s.chain m w ≠ 0) :
    ∃ i : s.Letter, f i.val < s.visits i w := by
  obtain ⟨d,hd,hf⟩ := h
  obtain ⟨hl,hr⟩ := mem_Icc.mp hd
  rw [Saturation.count_segSums_eq_count_add_multiSegSums,
    (Saturation.adjSumGe_iff_count_multiSegSums_zero (s.gaps_pos w)).mp (s.path_adj w hw)
      _ hl hr,Nat.add_zero] at hf
  have hm : d ∈ s.gaps w := List.count_pos_iff.mp (by omega)
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
  exact ⟨w j,by rw [← s.gaps_count]; exact hf⟩

theorem singles_bound (f : ℕ → ℕ) (gap : ℕ) (hg : 40*log s.K ≤ (gap:ℝ))
    {η : ℝ} (he : 0 < η) (t : ℝ)
    (hf : ∀ i : s.Letter,
      (gap:ℝ)+1 + m*(1+η)*(s.H i/s.Z + 2/(s.K:ℝ)^3) + t ≤ f i.val) :
    ∑ w ∈ univ.filter (fun w : Fin m → s.Letter => s.shortFailure f w),
        markovPathDist s.chain m w ≤
      s.K * (((1+gap:ℕ):ℝ)*exp (-(log (1+η)*t/((1+gap:ℕ):ℝ)))) := by
  let U (i : s.Letter) := univ.filter (fun w : Fin m → s.Letter =>
    (gap:ℝ)+1 + m*(1+η)*(s.H i/s.Z + 2/(s.K:ℝ)^3) + t ≤ s.visits i w)
  have hc : Fintype.card s.Letter ≤ s.K := by
    simp only [Letter,Fintype.card_coe,Nat.card_Icc]
    omega
  refine (finite_union _ (isProb_markovPathDist s.chain m).nonneg _ U ?_
    (fun i => s.visit_tail i gap hg he t)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
  intro w hw h
  obtain ⟨i,hi⟩ := s.short_witness f w (mem_filter.mp hw).2 h
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,(hf i).trans (Nat.cast_le.mpr hi.le)⟩⟩

end Settings
end Sublinear
#print axioms Sublinear.Settings.singles_bound
