import Counting.LowerBounds.LayerBet

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}
variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w
open Shannon Real RulerScaling WordMass
variable {i : ℕ} {W : ℕ → List ℕ → ℝ} {t : ℝ}

local notation "D" => J
local notation "d" => M
local notation "A" => mixingCost k s w

lemma excess_visit (h : Profile k s L B w) {η : ℝ} (he : 0 ≤ η)
    {j : ℕ} (_hj : j ∈ D) (hd : 1 ≤ η*d j)
    (g : List ℕ) (hg : ∀ i ∈ g, i ∈ D)
    (hb : (1+η)*(∑ i ∈ D, (g.count i:ℝ)*P i j) + 2*η*d j < (g.count j:ℝ)) :
    W i g * exp (log (1+η)*η*d j) ≤ visits P W i j (log (1+η)) g := by
  have ht := log_nonneg (show 1 ≤ 1+η by linarith)
  have hn : g ≠ [] := by
    intro hh
    rw [hh] at hb
    simp at hb
    nlinarith
  let f := fun i => P i j
  rw [← by_count g hg f] at hb
  have ha : 0 ≤ (g.map f).sum :=
    List.sum_nonneg fun z hz => by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      exact h.nn (hg i hi) _
  have hh := congrArg (fun l : List ℕ => (l.map f).sum) (List.dropLast_append_getLast hn)
  simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at hh
  have hu' : (g.dropLast.map f).sum ≤ (g.map f).sum := by
    rw [← hh]
    exact le_add_of_nonneg_right (h.nn (hg _ (List.getLast_mem hn)) _)
  rw [visits,if_neg hn,exp_log (by positivity : 0 < 1+η)]
  apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [exp_le_exp,add_sub_cancel_left]
  change _ ≤ _ - η*(g.dropLast.map f).sum
  linarith [mul_le_mul_of_nonneg_left hb.le ht,mul_le_mul_of_nonneg_left hd ht,
    mul_le_mul_of_nonneg_right (log_rate he) ha,mul_le_mul_of_nonneg_left hu' he]

theorem visit_tail (h : Profile k s L B w) (hw : Law J P W) (hi : i ∈ D)
    {η c : ℝ} (he : 0 ≤ η) (hlow : 1 ≤ η*(w (k+s)*L))
    (hz : 2*η*A < ∑ j ∈ D, (d j:ℝ))
    (n : ℕ) (hbudget : (n:ℝ) + (2*c+4)*η*A ≤ c*(∑ j ∈ D, (d j:ℝ)))
    (S : List (List ℕ)) (nd : S.Nodup) (letters : ∀ g ∈ S, ∀ i ∈ g, i ∈ D)
    (depth : ∀ g ∈ S, g.length = n)
    (bad : ∀ g ∈ S, ∃ j ∈ D, c*d j < (g.count j:ℝ)) :
    (S.map (W i)).sum ≤ (D).card * exp (-(log (1+η)*η*(w (k+s)*L))) := by
  let t := log (1+η)
  have ht : 0 ≤ t := log_nonneg (by linarith)
  let f := fun j => visits P W i j t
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
      have hd := h.floor_mass hj
      have hn (i) : 0 ≤ f i g := by unfold f visits; split <;> positivity
      apply le_trans _ (single_le_sum (fun i _ => hn i) hj)
      by_cases hmg : 0 ≤ W i g
      · apply le_trans _ (excess_visit h he hj
          (hlow.trans (mul_le_mul_of_nonneg_left hd he)) g (letters g hg) hb)
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hd (mul_nonneg ht he))) hmg
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hmg) (exp_pos _).le).trans (hn j)
    _ ≤ _ := by
      rw [exchange]
      simpa [f] using sum_le_sum (s:=D) (fun j hj =>
        visits_bound h hw hi hj ht S nd letters n depth)

end RulerInterval.Layers
#print axioms RulerInterval.Layers.visit_tail
