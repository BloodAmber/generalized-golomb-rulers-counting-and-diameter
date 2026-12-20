import Counting.LowerBounds.CriticalActivity

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers.Scale MarkTilt Deletion
open scoped Topology
variable {K n j : ℕ} {f : ℕ → ℕ} {c d r s t u v : ℝ}

def centered (f : ℕ → ℕ) (c : ℝ) (n : ℕ) :=
  partition f c n*exp (-centerCost c (layer 1 n))

lemma centered_sum (f : ℕ → ℕ) (c : ℝ) (n : ℕ) :
    centered f c n = ∑ A ∈ sets n f,
      exp ((c-1)*log (layer 1 n)*((A.card:ℝ)-(layer 1 n:ℝ)^2/2)-mainTerm 1 (layer 1 n)) := by
  rw [centered,partition,sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [activity,← exp_nat_mul,← exp_add,centerCost]
  congr 1
  ring

lemma bracket (f : ℕ → ℕ) (n : ℕ) (hu : u ≤ c) (hv : c ≤ v) :
    centered f c n ≤ centered f u n+centered f v n := by
  simp only [centered_sum,← sum_add_distrib]
  refine sum_le_sum fun A _ => ?_
  let L := log (layer 1 n)*((A.card:ℝ)-(layer 1 n:ℝ)^2/2)
  rcases le_total L 0 with h|h
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [exp_le_exp]
    unfold L at h
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) h]
  apply le_add_of_nonneg_of_le (exp_pos _).le
  rw [exp_le_exp]
  unfold L at h
  linarith only [mul_nonneg (sub_nonneg.mpr hv) h]

lemma centered_exp (f : ℕ → ℕ) (c : ℝ) (n : ℕ) (hs : 0 < size (layer 1 n)) :
    centered f c n = exp (pressure f c n*size (layer 1 n)) := by
  rw [pressure,div_mul_cancel₀ _ hs.ne',sub_eq_add_neg,exp_add,exp_log (partition_pos f c n)]
  rfl

def potential (s c : ℝ) := π^2/6/c+c*s/6

lemma brackets (s : ℝ) (hc : 0 < c) (ht : potential s c < t) :
    ∃ u v : ℝ, 0 < u ∧ u < c ∧ c < v ∧ potential s u < t ∧ potential s v < t := by
  have hh : ContinuousAt (potential s) c := by unfold potential; fun_prop (disch:=positivity)
  obtain ⟨u,hu,hc',htu⟩ := ((show ∀ᶠ u : ℝ in 𝓝[<] c, u < c from self_mem_nhdsWithin).and
    (((show ∀ᶠ u in 𝓝 c, 0 < u from lt_mem_nhds hc).filter_mono nhdsWithin_le_nhds).and
      (hh.continuousWithinAt.eventually (gt_mem_nhds ht)))).exists
  obtain ⟨v,hv,htv⟩ := ((show ∀ᶠ v : ℝ in 𝓝[>] c, c < v from self_mem_nhdsWithin).and
    (hh.continuousWithinAt.eventually (gt_mem_nhds ht))).exists
  exact ⟨u,v,hc',hu,hv,htu,htv⟩

end RulerInterval.Critical
#print axioms RulerInterval.Critical.bracket
