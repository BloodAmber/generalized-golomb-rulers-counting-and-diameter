import Diameter.Sublinear.SublinearBand

noncomputable section
namespace Sublinear.Settings
open Finset
variable (s : Settings)

def forecast (z : s.Letter) := 2*s.avg s.baseRate z + 9*s.δ*s.baseRate z

def localRate (d : ℕ) (a z : s.Letter) :=
  s.forecast z - if 10*d ≤ 21*s.K then s.gain a z else 0

lemma forecast_mean :
    s.Z * (∑ z, s.π z * s.forecast z) ≤ 200017/100000*s.K := by
  have he : (∑ z, s.π z * s.forecast z) =
      (2+9*s.δ) * ∑ z, s.π z * s.baseRate z := by
    have hh (z : s.Letter) : s.π z * s.forecast z =
        2*(s.π z * s.avg s.baseRate z) + 9*s.δ*(s.π z*s.baseRate z) := by
      unfold forecast; ring
    simp_rw [hh]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum,avg_inv,add_mul]
  rw [he,mul_left_comm]
  have hl := s.lower
  have h := mul_le_mul_of_nonneg_left s.rate_mean (by positivity : 0 ≤ 2+9*s.δ)
  apply h.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hu := s.upperBound
  nlinarith [mul_le_mul hu hu hl (by norm_num)]

theorem local_mean (hk : 100 ≤ s.K) (d : ℕ) :
    s.Z * (∑ a, s.π a * s.avg (s.localRate d a) a) ≤
      (if 10*d ≤ 21*s.K then (19981:ℝ)/10000 else 200017/100000)*s.K := by
  by_cases h : 10*d ≤ 21*s.K
  · have he (a : s.Letter) : s.avg (s.localRate d a) a =
        s.avg s.forecast a - s.avg (s.gain a) a := by
      simp only [avg,localRate,h,if_true,mul_sub,sum_sub_distrib]
    simp only [he,mul_sub,sum_sub_distrib,if_pos h]
    rw [avg_inv]
    linarith [s.forecast_mean,s.gain_mean hk,Nat.cast_nonneg s.K (α:=ℝ)]
  · have he (a : s.Letter) : s.localRate d a = s.forecast := by
      funext z; simp [localRate,h]
    simp only [he,avg_inv,if_neg h]
    exact s.forecast_mean

open Adjacency

private lemma extend_last {T z i : ℕ} (g : List ℕ) (hg : AdjOk T (g++[z]))
    (hi : T ≤ z+i) : AdjOk T (g++[z,i]) := by
  induction g with
  | nil => exact ⟨hi,trivial⟩
  | cons a g ih =>
    cases g with
    | nil => exact ⟨hg.1,ih hg.2⟩
    | cons b l => exact ⟨hg.1,ih hg.2⟩

def slots (d : ℕ) (a z i : s.Letter) : ℝ :=
  2 - if 10*d ≤ 21*s.K ∧ a ∈ s.band ∧ z ∈ s.band ∧ i ∈ s.band then 1 else 0

lemma local_eq (d : ℕ) (a z : s.Letter) :
    s.localRate d a z = (∑ i, s.P z i * (s.slots d a z i * s.baseRate i)) +
      9*s.δ*s.baseRate z := by
  have he (i : s.Letter) : s.P z i * (s.slots d a z i * s.baseRate i) =
      2*(s.P z i * s.baseRate i) -
      (if 10*d ≤ 21*s.K ∧ a ∈ s.band ∧ z ∈ s.band ∧ i ∈ s.band
       then s.P z i * s.baseRate i else 0) := by
    unfold slots
    split <;> ring
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum]
  unfold localRate forecast avg gain
  by_cases h : 10*d ≤ 21*s.K
  · by_cases ha : a ∈ s.band
    · by_cases hz : z ∈ s.band
      · simp only [h,ha,hz,true_and,if_true,← sum_filter,filter_mem_eq_inter,univ_inter]
        ring
      · simp [h,hz]
    · simp [h,ha]
  · simp [h]

theorem local_predict {d : ℕ} (hd : 2*s.K < d) (a z : s.Letter) (g : List ℕ)
    (hg : AdjOk (s.K+1) (g++[a.val,z.val])) :
    ∑ i : s.Letter, s.P z i * (∑ k ∈ s.candidates d (g++[a.val,z.val,i.val]) i,
      s.P i k) ≤ s.localRate d a z := by
  rw [local_eq]
  have hb := s.predict_bound z hg hd (s.slots d a z)
  simp only [List.append_assoc,List.cons_append,List.nil_append] at hb
  apply hb
  intro i hi
  unfold slots
  split
  · next h =>
      have hc := s.one_choice g i (mem_filter.mp h.2.1).2 (mem_filter.mp h.2.2.1).2
        (mem_filter.mp h.2.2.2).2 hd h.1
      norm_num
      exact_mod_cast hc
  · have hzi := (s.support z i).mp hi
    have hx := extend_last (T:=s.K+1) (z:=z.val) (i:=i.val) (g++[a.val])
      (by simpa using hg) (by omega)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at hx
    have hc := s.two_choices (d:=d) hx (s.candidates d (g++[a.val,z.val,i.val]) i)
      (fun _ h => (mem_filter.mp h).2.2)
    rw [sub_zero]
    exact_mod_cast hc

end Sublinear.Settings
#print axioms Sublinear.Settings.local_mean
#print axioms Sublinear.Settings.local_predict
