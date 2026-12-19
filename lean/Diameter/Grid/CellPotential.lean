import Diameter.Construction.CellColor
noncomputable section
namespace RulerGrid
open Finset Real
variable {N h : ℕ} {A : Finset ℕ}

lemma group_exp (ha : A ⊆ range N) (hh : 0 < h) (d : ℕ) (c : Color) (t : ℝ) :
    avg (fun σ : Draw N h => exp (t*groupCount A d c σ)) ≤
      exp ((exp t-1)*avg (fun σ : Draw N h => groupCount A d c σ)) := by
  haveI : NeZero h := ⟨hh.ne'⟩
  have ht := matching_exp (color_matching ha h d c)
    (fun e => targetHit h d (e.2-e.1)) (by
      intro e _ x y
      simp only [targetHit]
      split <;> simp) t
  unfold groupCount
  rw [avg_sum (group A h d c) (fun e (σ : Draw N h) => targetHit h d (e.2-e.1)
    (σ (index N e.1)) (σ (index N e.2)))]
  exact ht

def charge (N h : ℕ) (A : Finset ℕ) (t a : ℝ) (d : ℕ) (c : Color) (σ : Draw N h) :=
  t*groupCount A d c σ -
    ((exp t-1)*avg (fun τ : Draw N h => groupCount A d c τ)+a)

lemma charge_mean (ha : A ⊆ range N) (hh : 0 < h) (t a : ℝ) (d : ℕ) (c : Color) :
    avg (fun σ => exp (charge N h A t a d c σ)) ≤ exp (-a) := by
  let b := (exp t-1)*avg (fun τ : Draw N h => groupCount A d c τ)
  have ht : avg (fun σ : Draw N h => exp (t*groupCount A d c σ)) ≤ exp b :=
    group_exp ha hh d c t
  have he : avg (fun σ => exp (charge N h A t a d c σ)) =
      avg (fun σ : Draw N h => exp (t*groupCount A d c σ)) / exp (b+a) := by
    simp only [charge,b,avg,exp_sub,← sum_div]
    ring
  rw [he]
  refine (div_le_div_of_nonneg_right ht (exp_pos _).le).trans_eq ?_
  rw [← exp_sub,show b-(b+a) = -a by ring]

lemma sample_below {X : Type} [Fintype X] [Nonempty X] (F : X → ℝ) (hf : avg F < 1) :
    ∃ x, F x < 1 := by
  by_contra! hn
  have he := sum_le_sum (s:=univ) (fun x _ => hn x)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  exact not_lt.mpr ((one_le_div (Nat.cast_pos.mpr Fintype.card_pos)).mpr he) hf

theorem simultaneous (ha : A ⊆ range N) (hh : 0 < h) (S : Finset ℕ) (t a : ℝ)
    (hsmall : (S.card:ℝ)*4*exp (-a) < 1) :
    ∃ σ : Draw N h, ∀ d ∈ S,
      t*(pairs (A.image (lifted σ)) d:ℝ) < (exp t-1)*jitterMean A h d+4*a := by
  haveI : NeZero h := ⟨hh.ne'⟩
  let F := fun σ : Draw N h => ∑ d ∈ S, ∑ c, exp (charge N h A t a d c σ)
  have hF : avg F < 1 := by
    unfold F
    rw [avg_sum _ (fun d σ => ∑ c, exp (charge N h A t a d c σ))]
    refine lt_of_le_of_lt (b:=∑ _d ∈ S, ∑ _c : Color, exp (-a)) ?_ ?_
    · apply sum_le_sum
      intro d _
      rw [avg_sum _ (fun c σ => exp (charge N h A t a d c σ))]
      exact sum_le_sum fun c _ => charge_mean ha hh t a d c
    · simpa [Color,Fintype.card_prod,mul_assoc] using hsmall
  obtain ⟨σ,hσ⟩ := sample_below F hF
  refine ⟨σ,fun d hd => ?_⟩
  have hx (c : Color) : charge N h A t a d c σ < 0 := by
    rw [← exp_lt_one_iff]
    refine lt_of_le_of_lt ?_ hσ
    exact (single_le_sum (f:=fun c => exp (charge N h A t a d c σ))
      (fun _ _ => (exp_pos _).le) (mem_univ c)).trans
      (single_le_sum (f:=fun d => ∑ c, exp (charge N h A t a d c σ))
      (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le) hd)
  have he := sum_lt_sum_of_nonempty univ_nonempty (fun c _ => hx c)
  simp only [charge,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,
    nsmul_eq_mul,mul_zero,color_total] at he
  rw [← avg_sum _ (fun c (τ : Draw N h) => groupCount A d c τ)] at he
  simp_rw [color_total,lift_average ha hh] at he
  norm_num [Color] at he
  linarith

end RulerGrid
#print axioms RulerGrid.simultaneous
