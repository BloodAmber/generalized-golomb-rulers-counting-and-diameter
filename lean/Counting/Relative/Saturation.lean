import Counting.Relative.IntervalTotal

noncomputable section
namespace RulerInterval.Relative
open scoped Classical
open Greedy Finset Real Filter
variable {K n : ℕ}

/-- All pairs contribute, including nonconsecutive marks. -/
def freq (A : Finset ℕ) (d : ℕ) := (Marks.differences (Marks.sorted A)).count d

def weightedDeficit (K : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ d ∈ Icc 1 K, ((lmCap d:ℝ) - freq A d) * ((K:ℝ) - d)

def exceptional (K n : ℕ) (t : ℝ) :=
  (sets n lmCap).filter fun A => t ≤ rate K (40/log K) / 2 * weightedDeficit K A

private def profile (K : ℕ) (A : Finset ℕ) : Fin K → Fin K :=
  fun i => ⟨min (freq A i) i.val, (min_le_right _ _).trans_lt i.isLt⟩

private def cap (p : Fin K → Fin K) (d : ℕ) :=
  if h : d < K then (p ⟨d,h⟩).val else lmCap d

private lemma fits {A : Finset ℕ} (ha : A ∈ sets n lmCap) :
    A ∈ sets n (cap (profile K A)) := by
  obtain ⟨hm,h⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨hm,fun d => ?_⟩
  change freq A d ≤ cap _ d
  have hd : freq A d ≤ lmCap d := h d
  unfold cap
  split
  · exact le_min le_rfl (hd.trans (Nat.sub_le d 1))
  · exact hd

private lemma saving {δ : ℝ} (hr : Ready K δ) {A : Finset ℕ} (ha : A ∈ sets n lmCap) :
    cost (rate K δ) (RulerInterval.price K δ) K n (cap (profile K A)) + rate K δ / 2 * weightedDeficit K A ≤
      cost (rate K δ) (RulerInterval.price K δ) K n lmCap := by
  unfold cost weightedDeficit
  rw [mul_sum,add_assoc,← sum_add_distrib]
  apply add_le_add le_rfl
  refine sum_le_sum fun d hd => ?_
  have hm : freq A d ≤ lmCap d := (mem_filter.mp ha).2 d
  by_cases h : d < K
  · have he : cap (profile K A) d = freq A d := by
      simp [cap,profile,h,min_eq_left (hm.trans (Nat.sub_le d 1))]
    rw [he]
    linarith [mul_le_mul_of_nonneg_left (hr.lower hd)
      (sub_nonneg.mpr (Nat.cast_le.mpr hm : (freq A d:ℝ) ≤ lmCap d))]
  · have eq : d = K := le_antisymm (mem_Icc.mp hd).2 (le_of_not_gt h)
    subst d
    simp [cap]

private lemma profiles {t : ℝ} (hr : Ready K (40/log K)) :
    ((exceptional K n t).card:ℝ) ≤ (K:ℝ)^K * (1 + (n:ℝ)*(n+1)*K) *
      exp (cost (rate K (40/log K)) (RulerInterval.price K (40/log K)) K n lmCap - t) := by
  let P := (exceptional K n t).image (profile K)
  let C := cost (rate K (40/log K)) (RulerInterval.price K (40/log K)) K n
  have sub : exceptional K n t ⊆ P.biUnion (fun p => sets n (cap p)) := by
    intro A ha
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ ha,fits (mem_filter.mp ha).1⟩
  apply (Nat.cast_le.mpr ((card_le_card sub).trans card_biUnion_le)).trans
  rw [Nat.cast_sum,mul_assoc]
  have hp : (P.card:ℝ) ≤ (K:ℝ)^K := by
    exact_mod_cast (show P.card ≤ K^K by simpa [Fintype.card_fun] using card_le_univ P)
  apply le_trans _ (mul_le_mul_of_nonneg_right hp (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p h => ?_
  obtain ⟨A,ha,rfl⟩ := mem_image.mp h
  obtain ⟨hm,ht⟩ := mem_filter.mp ha
  have hs : C (cap (profile K A)) ≤ C lmCap - t :=
    le_sub_iff_add_le.mpr ((add_le_add le_rfl ht).trans (saving hr hm))
  have hc : 0 ≤ C (cap (profile K A)) :=
    add_nonneg (mul_nonneg hr.bp.le (Nat.cast_nonneg _))
      (sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _) (hr.nn d))
  apply (upper hr n _).trans
  rw [add_mul,one_mul]
  exact add_le_add (one_le_exp (hc.trans hs)) (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr hs) (by positivity))

lemma profile_factor (hk : 30 ≤ K) (hl : 12000000 ≤ log K) (hn : (n:ℝ) ≤ width K) :
    (K:ℝ)^K * (1 + (n:ℝ)*(n+1)*K) ≤ exp (2*loss K) := by
  have h : (30:ℝ) ≤ K := by exact_mod_cast hk
  have h1 := hn.trans (width_le hk)
  have h2 : 1 ≤ (K:ℝ)^4 := one_le_pow₀ (by linarith)
  have h3 : (n:ℝ)+1 ≤ (K:ℝ)^5 := by
    rw [pow_succ]
    nlinarith
  have h4 : 1 + (n:ℝ)*(n+1)*K ≤ (K:ℝ)^11 := by
    have ht : (n:ℝ)*(n+1)*K ≤ (K:ℝ)^4 * ((K:ℝ)^5) * K := by gcongr
    have he : 1 ≤ (K:ℝ)^10 := one_le_pow₀ (by linarith)
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (K:ℝ)^10 by positivity)]
  apply (mul_le_mul_of_nonneg_left h4 (pow_nonneg (Nat.cast_nonneg _) K)).trans
  have hp : 0 < (K:ℝ) := by linarith
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_exp]
  norm_num
  nlinarith [(loss_bounds hk hl).1]

theorem deficit_tail : ∀ᶠ n : ℕ in atTop,
    let K := RulerInterval.layer 1 n
    ∀ t : ℝ, ((exceptional K n t).card:ℝ) ≤
      (sets n lmCap).card * exp (123*loss K - t) := by
  filter_upwards [lower_precision one_pos lower_linear,
    (layer_limit one_pos).eventually (eventually_ge_atTop 30),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (layer_limit one_pos))).eventually (eventually_ge_atTop 12000000)] with n h hk hl
  intro K t
  change 30 ≤ K at hk
  change 12000000 ≤ log K at hl
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < log K := by linarith
  have hn : (n:ℝ) ≤ width K := by
    have he : (n:ℝ) ≤ 1*((K:ℝ)+1)^3/3 := (layer_bracket one_pos n).2
    unfold width
    nlinarith
  have hlow : mainTerm 1 K ≤ log (sets n lmCap).card + loss K := by
    have hh := h (1/log K) (by change 1 ≤ 1/log K*(log K+1)
                               rw [div_mul_eq_mul_div,one_mul,one_le_div hp]; linarith)
    change mainTerm 1 K ≤ log (sets n lmCap).card + 1*(1/log K)*(K:ℝ)^2 at hh
    rw [show 1*(1/log K)*(K:ℝ)^2 = loss K by unfold loss; ring] at hh
    exact hh
  have ha : 0 < ((sets n lmCap).card:ℝ) := by
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨∅,by simp [sets,Marks.sorted,Marks.differences]⟩)
  have hr := (ready_log (by linarith : 1 ≤ (K:ℝ)) (by positivity : 0 < 40/log K)
    ((div_le_one hp).mpr (by linarith)) (by rw [div_mul_cancel₀ _ hp.ne'])).1
  apply (profiles hr).trans
  apply (mul_le_mul_of_nonneg_right (profile_factor hk hl hn) (exp_pos _).le).trans
  rw [← exp_add,← exp_log ha,← exp_add,exp_le_exp]
  linarith [cost_at_width hk hl hn hr rfl]


def missingPairs (K : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ d ∈ Icc 1 K, ((lmCap d:ℝ) - freq A d)

lemma strip_bound (hk : 30 ≤ K) (hl : 12000000 ≤ log K)
    (f : ℕ → ℕ) (hf : ∀ d, f d ≤ lmCap d) :
    8 * (∑ d ∈ Icc 1 K, ((lmCap d:ℝ) - f d)) ≤ rate K (40/log K) / 2 *
      (∑ d ∈ Icc 1 K, ((lmCap d:ℝ) - f d) * ((K:ℝ) - d)) + 136 * loss K := by
  have hk' : (30:ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < log K := by linarith
  let r := rate K (40/log K) / 2
  let z := 16*(K:ℝ)/log K
  let j := ⌈z⌉₊
  let T := Ioc (K-j) K
  have hr : 0 < r := by unfold r rate; positivity
  have hz : r*z = 8 := by
    unfold r z rate
    field_simp
    ring
  have hj : (T.card:ℝ) ≤ z + 1 := by
    have h : T.card ≤ j := by simp only [T,Nat.card_Ioc]; omega
    exact (Nat.cast_le.mpr h).trans (Nat.ceil_lt_add_one (by unfold z; positivity)).le
  have hh : ∑ d ∈ Icc 1 K, (if d ∈ T then 8*(K:ℝ) else 0) ≤ 136*loss K := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hs : ((Icc 1 K).filter fun d => d ∈ T) ⊆ T := fun _ h => (mem_filter.mp h).2
    apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans hj)
      (by positivity : 0 ≤ 8*(K:ℝ))).trans
    have hu : (K:ℝ) ≤ loss K := by nlinarith [(loss_bounds hk hl).1]
    unfold z
    rw [loss] at *
    field_simp
    apply div_le_div_of_nonneg_right _ hp.le
    rw [le_div_iff₀ hp] at hu
    linarith
  apply le_trans _ (add_le_add le_rfl hh)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have h1 : (f d:ℝ) ≤ lmCap d := Nat.cast_le.mpr (hf d)
  have h2 : (lmCap d:ℝ) ≤ K := Nat.cast_le.mpr ((Nat.sub_le d 1).trans (mem_Icc.mp hd).2)
  have h3 : (d:ℝ) ≤ K := Nat.cast_le.mpr (mem_Icc.mp hd).2
  by_cases ht : d ∈ T
  · rw [if_pos ht]
    exact le_add_of_nonneg_of_le (mul_nonneg hr.le
      (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3))) (by linarith [Nat.cast_nonneg (α:=ℝ) (f d)])
  rw [if_neg ht,add_zero]
  have he : j + d ≤ K := by
    simp only [T,mem_Ioc] at ht
    have := mem_Icc.mp hd
    omega
  have hu : z ≤ (K:ℝ)-d := (Nat.le_ceil z).trans (le_sub_iff_add_le.mpr (by exact_mod_cast he))
  have hw : 8 ≤ r*((K:ℝ)-d) := hz ▸ mul_le_mul_of_nonneg_left hu hr.le
  change _ ≤ r * _
  linarith [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr h1)]

theorem saturation : ∀ᶠ n : ℕ in atTop,
    let K := RulerInterval.layer 1 n
    ∀ u : ℝ, (((sets n lmCap).filter fun A =>
      33*loss K + u ≤ missingPairs K A).card:ℝ) ≤
      (sets n lmCap).card * exp (-(5*loss K + 8*u)) := by
  filter_upwards [deficit_tail,
    (layer_limit one_pos).eventually (eventually_ge_atTop 30),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (layer_limit one_pos))).eventually (eventually_ge_atTop 12000000)] with n ht hk hl
  intro K u
  change ∀ t : ℝ, ((exceptional K n t).card:ℝ) ≤ (sets n lmCap).card * exp (123*loss K - t) at ht
  apply le_trans _ (by
    simpa only [show 123*loss K - (128*loss K + 8*u) = -(5*loss K + 8*u) by ring]
      using ht (128*loss K + 8*u) : ((exceptional K n (128*loss K + 8*u)).card:ℝ) ≤ _)
  refine Nat.cast_le.mpr (card_le_card fun A ha => ?_)
  obtain ⟨hm,h⟩ := mem_filter.mp ha
  unfold missingPairs at h
  exact mem_filter.mpr ⟨hm,by unfold weightedDeficit; linarith [strip_bound (K:=K) hk hl (freq A) (mem_filter.mp hm).2]⟩

end RulerInterval.Relative
#print axioms RulerInterval.Relative.deficit_tail
#print axioms RulerInterval.Relative.strip_bound
#print axioms RulerInterval.Relative.saturation
