import Probability.Markov.ChainSeed

noncomputable section
open Classical MeasureTheory Set Rounding
namespace Marks
variable {n K : ℕ}

lemma rescale (f : ℝ → ℝ) {N a : ℝ} (hn : 0 < N) (ha : 0 < a) :
    (∫ u in Ioc (0:ℝ) 1, f (N*nextState a u)) =
      (∫ x in Ioc (N-N*a) N, f x)/(N*a) := by
  have he (u : ℝ) : N*nextState a u = N*a*u+(N-N*a) := by unfold nextState; ring
  simp_rw [he]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_add f (mul_pos hn ha).ne',
    mul_zero,zero_add,mul_one,add_sub_cancel,intervalIntegral.integral_of_le
      (sub_le_self N (mul_pos hn ha).le),smul_eq_mul,div_eq_inv_mul]

def event (w : Fin n → Fin (K+1)) := (cell w).indicator (1 : (Fin n → ℝ) → ℝ)

lemma event_meas (w : Fin n → Fin (K+1)) : Measurable (event w) :=
  measurable_one.indicator (measurable_cell w)

lemma event_int {A : Type} [MeasurableSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    (w : Fin n → Fin (K+1)) {f : A → Fin n → ℝ} (hf : Measurable f) :
    Integrable (fun x => event w (f x)) μ := by
  refine (integrable_const (1:ℝ)).mono' ((event_meas w).comp hf).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  unfold event
  by_cases h : f x ∈ cell w <;> simp [h]

lemma event_cons (w : Fin (n+1) → Fin (K+1)) (y : ℝ) (v : Fin n → ℝ) :
    event w (Fin.cons y v) =
      if ((K:ℝ)+1)*y ∈ bin (w 0) then event (Fin.tail w) v else 0 := by
  have he : Fin.cons y v ∈ cell w ↔ ((K:ℝ)+1)*y ∈ bin (w 0) ∧ v ∈ cell (Fin.tail w) := by
    change (∀ j : Fin (n+1), ((K:ℝ)+1)*((Fin.cons y v : Fin (n+1) → ℝ) j) ∈ bin (w j)) ↔ _
    rw [Fin.forall_fin_succ]
    simp [cell,box,Fin.tail]
  by_cases h : ((K:ℝ)+1)*y ∈ bin (w 0) <;>
    by_cases ht : v ∈ cell (Fin.tail w) <;> simp [event,Set.indicator,he,h,ht]

lemma seed_step (w : Fin (n+1) → Fin (K+1)) (a : ℝ) :
    (∫ u, event w (trajectory (n+1) a u) ∂seeds (n+1)) =
    ∫ u in Ioc (0:ℝ) 1, ∫ v, event w (path n (nextState a u,v)) ∂seeds n := by
  have hm : Measurable (fun u => trajectory (n+1) a u) :=
    (trajectory_meas (n+1)).comp (measurable_const.prodMk measurable_id)
  rw [seeds,integral_map (f:=fun u => event w (trajectory (n+1) a u)) (measurable_combine n).aemeasurable
    ((event_meas w).comp hm).aestronglyMeasurable]
  rw [integral_prod _ (event_int (f:=fun z => trajectory (n+1) a (combine n z)) w (hm.comp (measurable_combine n)))]
  simp [trajectory,combine,path,unitLaw]

#print axioms seed_step
#print axioms rescale
lemma future (n : ℕ) (w : Fin n → Fin (K+1)) (a : ℝ) (ha : a ∈ Ioc (0:ℝ) 1) :
    (∫ u, event w (trajectory n a u) ∂seeds n) =
      density K n w (((K:ℝ)+1)*a) / (((K:ℝ)+1)*a) := by
  have hp := ha.1
  have hn : 0 < ((K:ℝ)+1)*a := by positivity
  induction n generalizing a with
  | zero =>
    have he (u : Fin 0 → ℝ) : u ∈ cell w := fun j => Fin.elim0 j
    simp [event,he,density,max_eq_left hn.le,hn.ne']
  | succ n ih =>
    rw [seed_step,density,← rescale _ (by positivity) hp]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hy := state_range ha hu
    dsimp only
    simp only [path,combine,event_cons]
    by_cases hb : ((K:ℝ)+1)*nextState a u ∈ bin (w 0)
    · simp only [if_pos hb,part,indicator_of_mem hb]
      exact ih (Fin.tail w) _ hy hy.1 (mul_pos (by positivity) hy.1)
    · simp [hb,part]

#print axioms future
lemma first_change (f : ℝ → ℝ) {N : ℝ} (hn : 0 < N) :
    (∫ x in Ioc (0:ℝ) 1, (2/N)*f (N*x)) = (2/N^2)*∫ x in Ioc (0:ℝ) N, f x := by
  rw [integral_const_mul,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_left f hn.ne',mul_zero,mul_one,
    intervalIntegral.integral_of_le hn.le,smul_eq_mul]
  ring

lemma initial_cell (w : Fin (n+1) → Fin (K+1)) :
    (chain n).real (cell w) = rounded K n w := by
  rw [← integral_indicator_one (measurable_cell w)]
  change (∫ u, event w u ∂chain n) = _
  rw [chain,integral_map (path_meas n).aemeasurable (event_meas w).aestronglyMeasurable,
    integral_prod _ (event_int w (path_meas n)),initial_integral,rounded]
  rw [← first_change (first (w 0) (density K n (Fin.tail w))) (by positivity)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hp := hx.1
  simp only [path,combine,event_cons]
  by_cases hb : ((K:ℝ)+1)*x ∈ bin (w 0)
  · simp only [if_pos hb,first,indicator_of_mem hb,future _ _ x hx]
    field_simp
    ring
  · simp [hb,first]

#print axioms initial_cell

theorem chain_law (n : ℕ) : ChainLaw (chain n) where
  support := by
    let w : Fin (n+1) → Fin (0+1) := fun _ => 0
    have he : rounded 0 n w = 1 := by
      simpa [Fintype.sum_unique,w] using (rounded_prob 0 n).sum_eq_one
    have hm : chain n (cell w) = 1 := by
      have hh := (initial_cell w).trans he
      change (chain n (cell w)).toReal = 1 at hh
      rw [← ENNReal.ofReal_toReal (measure_ne_top (chain n) (cell w)),hh,ENNReal.ofReal_one]
    have ha : ∀ᵐ y ∂chain n, y ∈ cell w :=
      (mem_ae_iff_prob_eq_one (measurable_cell w)).mpr hm
    filter_upwards [ha] with y hy
    intro j
    simpa [w,bin] using hy j
  cells _ w := initial_cell w

#print axioms chain_law

theorem continuous_test (n : ℕ) {f : (Fin (n+1) → ℝ) → ℝ} (hf : Continuous f)
    {M : ℝ} (hp : 0 < M) (hb : ∀ y, |f y| ≤ M)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in Filter.atTop, ∃ hrm : n+1 ≤ m,
      ∀ pick : Rule, (∀ A ∈ rulers m, pick A ∈ A) →
      let S := sample m pick
      ((S.filter (fun x => ε < |LMScale.empirical hrm (avgTest m (index m) f) x -
        ∫ y, f y ∂chain n|)).card:ℝ) ≤ 2*(S.card*Real.exp (-(c*m))) := by
  let g := fun y => f y / M
  have hg : Continuous g := hf.div_const _
  have hb' (y) : |g y| ≤ 1 := by
    rw [show g y = f y / M from rfl,abs_div,abs_of_pos hp,div_le_one hp]
    exact hb y
  obtain ⟨c,hc,h⟩ := fixed_test_tail (chain_law n) (by omega) hg hb' (div_pos he hp)
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with m hm
  obtain ⟨hrm,ht⟩ := hm
  refine ⟨hrm,?_⟩
  intro pick hpick
  refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (ht pick hpick)
  intro x hx
  obtain ⟨hx,he'⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hx,?_⟩
  have heq : LMScale.empirical hrm (avgTest m (index m) g) x =
      LMScale.empirical hrm (avgTest m (index m) f) x / M := by
    simp only [LMScale.empirical,avgTest,g,← mul_div_assoc,Finset.sum_div]
  have hi : (∫ y, g y ∂chain n) = (∫ y, f y ∂chain n) / M := by
    simp only [g,div_eq_mul_inv,integral_mul_const]
  rw [heq,hi,← sub_div,abs_div,abs_of_pos hp]
  exact div_lt_div_of_pos_right he' hp

#print axioms continuous_test
end Marks
