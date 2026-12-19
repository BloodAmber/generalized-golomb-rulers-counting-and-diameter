import Diameter.Sublinear.SublinearLink

noncomputable section
namespace Sublinear.Settings
open Finset Real
variable (s : Settings)

lemma rate_cap (i : s.Letter) : s.baseRate i ≤ 2/((s.L:ℝ)+1) := by
  have hi := (mem_Icc.mp i.property).1
  have hi' : (s.L:ℝ)+1 ≤ i.val := by exact_mod_cast hi
  have hb := (retained_bounds s.lower s.upperBound s.cut (s.index i)).1
  change (1-1/100000:ℝ)*i.val ≤ s.H i at hb
  unfold baseRate
  rw [div_le_div_iff₀ (s.H_pos i) (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left hi' (by have := s.extra_nonneg i; positivity)) ?_
  by_cases h : i.val ≤ s.K/2
  · have hl := s.cut
    have he := omitted_split (show s.L ≤ s.K by omega) (weight s.K s.δ i.val)
    have hz : ∑ j ∈ Icc 1 s.L, weight s.K s.δ i.val j = 0 := by
      apply sum_eq_zero
      intro j hj
      have := mem_Icc.mp hj
      exact density_zero _ _ (by omega)
    rw [hz,zero_add] at he
    have ht : s.H i = target s.K s.δ i.val := he.trans (density_rows _ _ (s.index i))
    have hx : (1+s.extra i)*i.val = s.H i := by
      unfold extra bump
      rw [if_pos h,ht,target]
      ring
    linarith [Nat.cast_nonneg i.val (α:=ℝ)]
  · have hx : s.extra i = 0 := if_neg h
    rw [hx]
    linarith [Nat.cast_nonneg i.val (α:=ℝ)]

def rateScale := ((s.L:ℝ)+1)/6
lemma rateScale_pos : 0 < s.rateScale := by unfold rateScale; positivity

lemma local_range (d : ℕ) (a z : s.Letter) :
    0 ≤ s.localRate d a z ∧ s.rateScale * s.localRate d a z ≤ 1 := by
  rw [local_eq]
  have hl := s.lower
  have hz := s.baseRate_pos z
  have hu := s.upperBound
  have hp : 0 < (s.L:ℝ)+1 := by positivity
  constructor
  · refine add_nonneg (sum_nonneg fun i _ => mul_nonneg ((s.P_prob z).nonneg i)
      (mul_nonneg ?_ (s.baseRate_pos i).le)) (by positivity)
    unfold slots; split <;> norm_num
  · have ht : ∑ i, s.P z i * (s.slots d a z i * s.baseRate i) ≤ 2*(2/((s.L:ℝ)+1)) := by
      refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (mul_le_mul (show s.slots d a z i ≤ 2 by unfold slots; split <;> norm_num)
          (s.rate_cap i) (s.baseRate_pos i).le (by norm_num)) ((s.P_prob z).nonneg i)) ?_
      rw [← sum_mul,(s.P_prob z).sum_eq_one,one_mul]
    have hr := mul_le_mul (show 9*s.δ ≤ 1 by linarith) (s.rate_cap z) hz.le (by norm_num)
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ht hr) s.rateScale_pos.le) ?_
    unfold rateScale
    field_simp
    rw [div_le_one (by positivity)]
    linarith

open RulerMixing RulerWindowTV

def scaledPair (d : ℕ) (x : Fin 2 → s.Letter) := s.rateScale * s.ratePair d x

lemma pair_avg (d : ℕ) : s.average (s.scaledPair d) =
    s.rateScale * ∑ a, s.π a * s.avg (s.localRate d a) a := by
  unfold average
  rw [s.sum_last (n:=1),s.sum_last (n:=0)]
  rw [Fintype.sum_unique]
  simp only [avg,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun z _ => ?_
  let w : Fin 2 → s.Letter := Fin.snoc (Fin.snoc (default : Fin 0 → s.Letter) a) z
  have h0 : w 0 = a := by
    change w (Fin.castSucc (Fin.last 0)) = a
    unfold w
    rw [Fin.snoc_castSucc,Fin.snoc_last]
  have h1 : w 1 = z := Fin.snoc_last _ _
  change s.π (w 0) * (s.P (w 0) (w 1) * 1) *
    (s.rateScale * s.localRate d (w 0) (w 1)) = _
  rw [h0,h1]
  ring

def rateCoeff (d : ℕ) : ℝ :=
  if 10*d ≤ 21*s.K then 19981/10000 else 200017/100000

theorem scaled_mean (hk : 100 ≤ s.K) (d : ℕ) :
    s.average (s.scaledPair d) ≤ s.rateScale * (s.rateCoeff d * s.K / s.Z) := by
  rw [pair_avg]
  apply mul_le_mul_of_nonneg_left _ s.rateScale_pos.le
  rw [le_div_iff₀ s.Z_pos,mul_comm]
  exact s.local_mean hk d

end Sublinear.Settings
#print axioms Sublinear.Settings.scaled_mean
#print axioms Sublinear.Settings.local_range
