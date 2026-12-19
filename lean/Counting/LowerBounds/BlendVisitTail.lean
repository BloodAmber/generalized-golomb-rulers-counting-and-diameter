import Counting.LowerBounds.BlendBet

noncomputable section
namespace RulerInterval.Blend
open Finset Real
variable {k r i j d : ℕ}
local notation "D" => letters k r
local notation "P" => prob k r
local notation "d" => mass k r
local notation "M" => walk k r i

open WordMass
lemma excess_visit (h : Size k r) {η : ℝ} (he : 0 ≤ η)
    {j : ℕ} (_hj : j ∈ D) (hd : 1 ≤ η*d j)
    (g : List ℕ) (hg : ∀ i ∈ g, i ∈ D)
    (hb : (1+η)*(∑ i ∈ D, (g.count i:ℝ)*P i j) + 2*η*d j < (g.count j:ℝ)) :
    M g * exp (log (1+η)*η*d j) ≤ visits k r i j (log (1+η)) g := by
  have ht := log_nonneg (show 1 ≤ 1+η by linarith)
  have hn : g ≠ [] := by
    intro hh
    rw [hh] at hb
    simp at hb
    nlinarith
  let f := fun i => P i j
  unfold letters at hb
  rw [← by_count g hg f] at hb
  have ha : 0 ≤ (g.map f).sum :=
    List.sum_nonneg fun z hz => by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact nn h (hg i hi) _
  have hh := congrArg (fun l : List ℕ => (l.map f).sum) (List.dropLast_append_getLast hn)
  simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at hh
  have hu' : (g.dropLast.map f).sum ≤ (g.map f).sum := by
    rw [← hh]
    exact le_add_of_nonneg_right (nn h (hg _ (List.getLast_mem hn)) _)
  rw [visits,if_neg hn,exp_log (by positivity : 0 < 1+η)]
  apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [exp_le_exp,add_sub_cancel_left]
  change _ ≤ _ - η*(g.dropLast.map f).sum
  linarith [mul_le_mul_of_nonneg_left hb.le ht,mul_le_mul_of_nonneg_left hd ht,
    mul_le_mul_of_nonneg_right (log_rate he) ha,mul_le_mul_of_nonneg_left hu' he]

theorem visit_tail (h : Size k r) (hi : i ∈ D)
    {η c : ℝ} (he : 0 ≤ η) (hlow : 1 ≤ η*r)
    (hz : 2*η*(4*(k:ℝ)^2) < ∑ j ∈ D, (d j:ℝ))
    (n : ℕ) (hbudget : (n:ℝ) + (2*c+4)*η*(4*(k:ℝ)^2) ≤ c*(∑ j ∈ D, (d j:ℝ)))
    (S : List (List ℕ)) (nd : S.Nodup) (letters : ∀ g ∈ S, ∀ i ∈ g, i ∈ D)
    (depth : ∀ g ∈ S, g.length = n)
    (bad : ∀ g ∈ S, ∃ j ∈ D, c*d j < (g.count j:ℝ)) :
    (S.map M).sum ≤ (D).card * exp (-(log (1+η)*η*r)) := by
  let t := log (1+η)
  have ht : 0 ≤ t := log_nonneg (by linarith)
  let f := fun j => visits k r i j t
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ (S.map (fun g => ∑ j ∈ D, f j g)).sum := by
      apply sum_compare
      intro g hg
      have hm : ∑ j ∈ D, (g.count j:ℝ) = n := by
        simpa [depth g hg] using (by_count g (letters g hg) (fun _ => 1)).symm
      have hbad : ¬ ∀ j ∈ D, (g.count j:ℝ) ≤
          (1+η)*(∑ i ∈ D, (g.count i:ℝ)*P i j) + 2*η*d j := by
        intro hs
        obtain ⟨j,hj,hb⟩ := bad g hg
        exact not_le.mpr hb (visit_bound (c:=c) h he hs hz (by rw [hm]; exact hbudget) j hj)
      push_neg at hbad
      obtain ⟨j,hj,hb⟩ := hbad
      have hd := (mass_bounds h hj).1
      have hn (i) : 0 ≤ f i g := by unfold f visits; split <;> positivity
      apply le_trans _ (single_le_sum (fun i _ => hn i) hj)
      by_cases hmg : 0 ≤ M g
      · apply le_trans _ (excess_visit h he hj
          (hlow.trans (mul_le_mul_of_nonneg_left hd he)) g (letters g hg) hb)
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hd (mul_nonneg ht he))) hmg
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hmg) (exp_pos _).le).trans (hn j)
    _ ≤ _ := by
      unfold Blend.letters
      rw [exchange]
      simpa [Blend.letters,f] using sum_le_sum (s:=D) (fun j hj =>
        visits_bound h hi hj ht S nd letters n depth)

end RulerInterval.Blend
#print axioms RulerInterval.Blend.visit_tail
