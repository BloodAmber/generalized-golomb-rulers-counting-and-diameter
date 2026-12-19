import Counting.Relative.GapSlack

noncomputable section
namespace RulerInterval.LengthTilt
open Greedy Finset Real Relative Filter
open scoped Classical
variable {K n : ℕ} {A : Finset ℕ}

def reference (K : ℕ) (D : Finset ℕ) : ℝ :=
  (∑ i ∈ D ∩ Icc 1 K, (lmCap i:ℝ)) / ((K:ℝ)*(K-1)/2)

def empirical (A : Finset ℕ) (D : Finset ℕ) : ℝ :=
  (∑ i ∈ D, (hist A i:ℝ)) / gaps A

lemma total (K : ℕ) : ∑ i ∈ Icc 1 K, (lmCap i:ℝ) = (K:ℝ)*(K-1)/2 := by
  have he : ∑ i ∈ Icc 1 K, (lmCap i:ℝ) = ∑ i ∈ Icc 1 K, ((i:ℝ)-1) := by
    refine sum_congr rfl fun i hi => ?_
    rw [lmCap,Nat.cast_sub (mem_Icc.mp hi).1,Nat.cast_one]
  rw [he,sum_sub_distrib,linear_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  ring

lemma hist_le (A : Finset ℕ) (D : Finset ℕ) :
    ∑ i ∈ D, (hist A i:ℝ) ≤ gaps A := by
  have he : (code A).2.length = gaps A := by simpa [revWord] using word_length A
  rw [← he]
  unfold hist
  generalize (code A).2 = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons,beq_iff_eq,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,
      Nat.cast_one,sum_add_distrib,sum_ite_eq,List.length_cons]
    split <;> linarith

lemma lower_event (ha : A ∈ sets n lmCap) (D : Finset ℕ) :
    ∑ i ∈ D ∩ Icc 1 K, (lmCap i:ℝ) ≤ (∑ i ∈ D, (hist A i:ℝ)) + unused K A := by
  have hh : ∑ i ∈ D ∩ Icc 1 K, ((lmCap i:ℝ)-hist A i) ≤ unused K A :=
    sum_le_sum_of_subset_of_nonneg (inter_subset_right)
      (fun i _ _ => sub_nonneg.mpr (Nat.cast_le.mpr ((valid ha).1 i)))
  rw [sum_sub_distrib] at hh
  exact (sub_le_iff_le_add'.mp hh).trans (add_le_add
    (sum_le_sum_of_subset_of_nonneg (inter_subset_left) (fun i _ _ => Nat.cast_nonneg _)) le_rfl)

theorem event_bound (hk : 30 ≤ K) (hl : 12000000 ≤ log K) (ha : A ∈ sets n lmCap)
    (hu : unused K A ≤ 49*loss K) (hm : (gaps A:ℝ) ≤ (K:ℝ)*(K-1)/2+4*loss K)
    (D : Finset ℕ) : |empirical A D - reference K D| ≤ 159/log K := by
  let Q := (K:ℝ)*(K-1)/2
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < log K := by linarith
  have hq : 0 < Q := by
    unfold Q
    have : 0 < (K:ℝ)-1 := by linarith
    positivity
  have hb : 0 ≤ loss K := by unfold loss; positivity
  have hmin : (K:ℝ)^2/3 ≤ gaps A := by
    have ht := lower_event (K:=K) ha (Icc 1 K)
    rw [inter_self,total] at ht
    have hh : 12000000*loss K ≤ (K:ℝ)^2 := by
      rw [loss,← mul_div_assoc,div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (K:ℝ))]
    nlinarith [hist_le A (Icc 1 K)]
  have hg : 0 < (gaps A:ℝ) := lt_of_lt_of_le (by positivity) hmin
  have low (E : Finset ℕ) : reference K E - empirical A E ≤ 159/log K := by
    let c := ∑ i ∈ E ∩ Icc 1 K, (lmCap i:ℝ)
    have hc : c ≤ Q := (sum_le_sum_of_subset_of_nonneg (show E ∩ Icc 1 K ⊆ Icc 1 K from inter_subset_right)
      (fun i _ _ => Nat.cast_nonneg (lmCap i))).trans_eq (total K)
    have hr : reference K E ≤ 1 := (div_le_one hq).mpr hc
    have hn : 0 ≤ reference K E := div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) hq.le
    have he : reference K E * Q = c := div_mul_cancel₀ _ hq.ne'
    have ht : reference K E * gaps A ≤ c + 4*loss K := by
      change (gaps A:ℝ) ≤ Q + 4*loss K at hm
      linarith [mul_le_mul_of_nonneg_left hm hn,mul_le_mul_of_nonneg_right hr hb]
    have hf : 53*loss K ≤ 159/log K*gaps A := by
      rw [loss,← mul_div_assoc,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hp.le
      linarith
    have hs : c ≤ (∑ i ∈ E, (hist A i:ℝ)) + unused K A := lower_event ha E
    rw [empirical,sub_le_comm,le_div_iff₀ hg]
    linarith
  refine abs_le.mpr ⟨by linarith [low D],?_⟩
  let E := Icc 1 K \ D
  have hs : reference K D + reference K E = 1 := by
    rw [reference,reference,← add_div,div_eq_iff hq.ne',one_mul]
    have eq : E ∩ Icc 1 K = E := inter_eq_left.mpr sdiff_subset
    rw [eq,← sum_union (by
      exact disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).1 : Disjoint (D ∩ Icc 1 K) E)]
    rw [show D ∩ Icc 1 K ∪ E = Icc 1 K by ext; simp [E]; tauto]
    exact total K
  have he : empirical A D + empirical A E ≤ 1 := by
    rw [empirical,empirical,← add_div,div_le_one hg,← sum_union (by
      exact disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁ : Disjoint D E)]
    exact hist_le _ _
  linarith [low E]

end RulerInterval.LengthTilt
#print axioms RulerInterval.LengthTilt.event_bound
