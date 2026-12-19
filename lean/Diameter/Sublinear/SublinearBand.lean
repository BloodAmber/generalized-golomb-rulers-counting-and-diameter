import Diameter.Sublinear.SublinearPredict
import Diameter.Sublinear.SublinearMix

noncomputable section
namespace Sublinear.Settings
open Finset
variable (s : Settings)

def band := univ.filter (fun i : s.Letter => 4*s.K ≤ 5*i.val ∧ 25*i.val ≤ 24*s.K)

lemma band_card (hk : 100 ≤ s.K) : (15/100:ℝ)*s.K ≤ s.band.card := by
  have hl := s.cut
  have he : s.band.image Subtype.val = Icc ((4*s.K+4)/5) (24*s.K/25) := by
    ext j
    simp only [mem_image,band,mem_filter,mem_univ,true_and,mem_Icc]
    constructor
    · rintro ⟨i,h,rfl⟩
      omega
    · intro h
      exact ⟨⟨j,mem_Icc.mpr (by omega)⟩,by dsimp; omega,rfl⟩
  rw [← card_image_of_injective s.band Subtype.val_injective,he,Nat.card_Icc]
  have h : 15*s.K ≤ 100*(24*s.K/25+1-(4*s.K+4)/5) := by omega
  have hr : (15:ℝ)*s.K ≤ 100*((24*s.K/25+1-(4*s.K+4)/5 : ℕ):ℝ) := by exact_mod_cast h
  linarith

lemma band_step (hk : 100 ≤ s.K) (i : s.Letter) (hi : i ∈ s.band) :
    12/100 ≤ ∑ j ∈ s.band, s.P i j := by
  have h := (mem_filter.mp hi).2
  refine le_trans ?_ (sum_le_sum (s:=s.band) fun j hj => s.active_lower i j
    (by have := (mem_filter.mp hj).2; omega))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr s.size)]
  linarith [s.band_card hk]

def avg (f : s.Letter → ℝ) (i : s.Letter) := ∑ j, s.P i j * f j

lemma reverse_avg (f g : s.Letter → ℝ) :
    ∑ i, s.π i * (f i * s.avg g i) = ∑ j, s.π j * (g j * s.avg f j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  linear_combination f i * g j * s.balance i j

lemma avg_inv (g : s.Letter → ℝ) :
    ∑ i, s.π i * s.avg g i = ∑ j, s.π j * g j := by
  simpa only [one_mul,avg,mul_one, (s.P_prob _).sum_eq_one] using
    s.reverse_avg (fun _ => 1) g

lemma rate_identity (i : s.Letter) :
    s.Z * (s.π i * s.baseRate i) = 1+81/1000000+s.extra i := by
  unfold π baseRate
  have := s.H_pos i
  have := s.Z_pos
  field_simp; ring

lemma rate_mean :
    s.Z * (∑ i, s.π i * s.baseRate i) ≤ (1+81/1000000+2*s.δ)*s.K := by
  simp only [mul_sum,rate_identity,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hc : (univ : Finset s.Letter).card ≤ s.K := by
    rw [card_univ, Fintype.card_coe,Nat.card_Icc]
    omega
  linarith [s.extra_sum, (Nat.cast_le (α:=ℝ)).mpr hc]

lemma band_reverse (f g : s.Letter → ℝ) :
    ∑ i ∈ s.band, s.π i * (f i * ∑ j ∈ s.band, s.P i j * g j) =
    ∑ j ∈ s.band, s.π j * (g j * ∑ i ∈ s.band, s.P j i * f i) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  linear_combination f i * g j * s.balance i j

def gain (a z : s.Letter) :=
  if a ∈ s.band ∧ z ∈ s.band then ∑ i ∈ s.band, s.P z i * s.baseRate i else 0

theorem gain_mean (hk : 100 ≤ s.K) :
    216/100000*s.K ≤ s.Z * ∑ a, s.π a * s.avg (s.gain a) a := by
  let b := fun z : s.Letter => ∑ i ∈ s.band, s.P z i
  have he : (∑ a, s.π a * s.avg (s.gain a) a) =
      ∑ i ∈ s.band, s.π i * (s.baseRate i * ∑ z ∈ s.band, s.P i z * b z) := by
    rw [← s.band_reverse b s.baseRate]
    have hr := s.band_reverse (fun _ => 1) (fun z => ∑ i ∈ s.band, s.P z i * s.baseRate i)
    simp only [one_mul,mul_one] at hr
    unfold b
    simp_rw [mul_comm (∑ _ ∈ s.band, s.P _ _)]
    rw [← hr]
    conv_rhs => rw [← univ_inter s.band, ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ s.band
    · simp only [avg,gain,ha,true_and,if_true,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    · simp [avg,gain,ha]
  rw [he,mul_sum]
  calc
    _ ≤ ∑ _ ∈ s.band, (12/100:ℝ)*(12/100) := by
      rw [sum_const,nsmul_eq_mul]
      linarith [s.band_card hk]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      rw [← mul_assoc (s.π i),← mul_assoc,s.rate_identity]
      have hb : (12/100:ℝ)*(12/100) ≤ ∑ z ∈ s.band, s.P i z * b z := by
        refine le_trans (mul_le_mul_of_nonneg_right (s.band_step hk i hi) (by norm_num : (0:ℝ) ≤ 12/100)) ?_
        rw [sum_mul]
        exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (s.band_step hk z hz) ((s.P_prob i).nonneg z)
      exact hb.trans (le_mul_of_one_le_left (by linarith) (by linarith [s.extra_nonneg i]))

end Sublinear.Settings
#print axioms Sublinear.Settings.band_step
#print axioms Sublinear.Settings.rate_mean
#print axioms Sublinear.Settings.reverse_avg
#print axioms Sublinear.Settings.gain_mean
