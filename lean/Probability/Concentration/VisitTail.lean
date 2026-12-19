import Probability.Concentration.VisitTilt
import Probability.Concentration.InventoryTail

namespace RulerInterval
open Finset RulerScaling WordMass Real
noncomputable section
variable {K L : ℕ}
local notation "D" => Icc L K
local notation "P" => transitionKernel (K+1) (stockR K L)
local notation "M" => stationaryMass K (inventory K L)
local notation "d" => degree K L

lemma by_count (g : List ℕ) (hg : ∀ i ∈ g, i ∈ D) (f : ℕ → ℝ) :
    (g.map f).sum = ∑ i ∈ D, (g.count i:ℝ) * f i := by
  induction g with
  | nil => simp
  | cons x g ih =>
    have hx := hg x (by simp)
    rw [List.map_cons,List.sum_cons,ih (fun i hi => hg i (by simp [hi]))]
    simp only [List.count_cons,Nat.cast_add,add_mul,sum_add_distrib]
    rw [add_comm]
    congr 1
    have he (i : ℕ) : ((if x == i then 1 else 0 : ℕ):ℝ) * f i =
        if i = x then f i else 0 := by
      by_cases h : x = i <;> simp [h,Ne.symm]
    simp [he,hx]

lemma log_rate {η : ℝ} (he : 0 ≤ η) :
    η ≤ log (1+η)*(1+η) := by
  have hp : 0 < 1+η := by positivity
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hh
  have h := mul_le_mul_of_nonneg_right hh hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne'] at h
  linarith

lemma excess_visit (hl : 1 ≤ L) (hu : L ≤ K) {η : ℝ} (he : 0 ≤ η)
    {j : ℕ} (_hj : j ∈ D) (hd : 1 ≤ η*d j)
    (g : List ℕ) (hg : ∀ i ∈ g, i ∈ D)
    (hb : (1+η)*(∑ i ∈ D, (g.count i:ℝ)*P i j) + 2*η*d j < (g.count j:ℝ)) :
    M g * exp (log (1+η)*η*d j) ≤ visits K L j (log (1+η)) g := by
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
      exact kernel_nn hl hu (hg i hi) _
  have hh := congrArg (fun l : List ℕ => (l.map f).sum) (List.dropLast_append_getLast hn)
  simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at hh
  have hu' : (g.dropLast.map f).sum ≤ (g.map f).sum := by
    rw [← hh]
    exact le_add_of_nonneg_right (kernel_nn hl hu (hg _ (List.getLast_mem hn)) _)
  rw [visits,if_neg hn,exp_log (by positivity : 0 < 1+η)]
  apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [exp_le_exp,add_sub_cancel_left]
  change _ ≤ _ - η*(g.dropLast.map f).sum
  linarith [mul_le_mul_of_nonneg_left hb.le ht,mul_le_mul_of_nonneg_left hd ht,
    mul_le_mul_of_nonneg_right (log_rate he) ha,mul_le_mul_of_nonneg_left hu' he]

lemma exchange (S : List (List ℕ)) (f : ℕ → List ℕ → ℝ) :
    (S.map (fun g => ∑ j ∈ D, f j g)).sum = ∑ j ∈ D, (S.map (f j)).sum := by
  induction S with
  | nil => simp
  | cons g S ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

theorem visit_tail (hl : 1 ≤ L) (hu : 2*L ≤ K+1)
    {η c : ℝ} (he : 0 ≤ η) (hlow : 1 ≤ η*L)
    (hz : 2*η*(K:ℝ)^2 < ∑ j ∈ D, (d j:ℝ))
    (n : ℕ) (hbudget : (n:ℝ) + (2*c+4)*η*(K:ℝ)^2 ≤ c*(∑ j ∈ D, (d j:ℝ)))
    (S : List (List ℕ)) (nd : S.Nodup) (letters : ∀ g ∈ S, ∀ i ∈ g, i ∈ D)
    (depth : ∀ g ∈ S, g.length = n)
    (bad : ∀ g ∈ S, ∃ j ∈ D, c*d j < (g.count j:ℝ)) :
    (S.map M).sum ≤ (D).card * exp (-(log (1+η)*η*L)) := by
  have hlu : L ≤ K := by omega
  let t := log (1+η)
  have ht : 0 ≤ t := log_nonneg (by linarith)
  let f := fun j => visits K L j t
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ (S.map (fun g => ∑ j ∈ D, f j g)).sum := by
      apply sum_compare
      intro g hg
      have hm : ∑ j ∈ D, (g.count j:ℝ) = n := by
        simpa [depth g hg] using (by_count g (letters g hg) (fun _ => 1)).symm
      have hbad : ¬ ∀ j ∈ D, (g.count j:ℝ) ≤
          (1+η)*(∑ i ∈ D, (g.count i:ℝ)*P i j) + 2*η*d j := by
        intro h
        obtain ⟨j,hj,hb⟩ := bad g hg
        exact not_le.mpr hb (visit_bound (c:=c) hl hlu he h hz (by rw [hm]; exact hbudget) j hj)
      push_neg at hbad
      obtain ⟨j,hj,hb⟩ := hbad
      have hd : (L:ℝ) ≤ d j := by
        have := (mem_Icc.mp hj).1
        exact_mod_cast (show L ≤ d j by unfold degree; omega)
      have hn (i) : 0 ≤ f i g := by unfold f visits; split <;> positivity
      apply le_trans _ (single_le_sum (fun i _ => hn i) hj)
      by_cases hmg : 0 ≤ M g
      · apply le_trans _ (excess_visit hl hlu he hj
          (hlow.trans (mul_le_mul_of_nonneg_left hd he)) g (letters g hg) hb)
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hd (mul_nonneg ht he))) hmg
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hmg) (exp_pos _).le).trans (hn j)
    _ ≤ _ := by
      rw [exchange]
      simpa using sum_le_sum (s:=D) (fun j hj =>
        visits_bound hl hlu hj ht S nd letters n depth)

end
end RulerInterval
#print axioms RulerInterval.excess_visit
#print axioms RulerInterval.visit_tail
