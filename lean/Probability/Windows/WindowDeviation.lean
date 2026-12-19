import Probability.Windows.WindowUpper
namespace RulerInterval
open Real Filter Topology Finset MeasureTheory Marks Classical
noncomputable section
variable {c ε : ℝ} {f : ℕ → ℕ} {r : ℕ}
variable {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]

lemma average_mul (a : ℝ) (u : (Fin r → ℝ) → ℝ) (K : ℕ) (g : List ℕ) :
    average K (fun y => a*u y) g = a*average K u g := by
  have hh (l : List ℕ) : cumulative (block r (scaled K (fun y => a*u y))) l =
      a*cumulative (block r (scaled K u)) l := by
    induction l with
    | nil => simp [cumulative]
    | cons x l ih =>
      rw [cumulative,cumulative,ih,mul_add]
      simp [block,scaled,mul_ite]
  rw [average,average,hh,mul_div_assoc]

def windowExceptions (n : ℕ) (f : ℕ → ℕ) (c ε : ℝ)
    (u : (Fin r → ℝ) → ℝ) (b : ℝ) :=
  (sets n f).filter (fun A => gaps A < r ∨ ε < |average (layer c n) u (code A).2 - b|)

lemma long_enough (hc : 0 < c) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, (r:ℝ) ≤ c/4*(layer c n:ℝ)^2 := by
  have hg : Tendsto (fun n => c/4*(layer c n:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp (layer_limit hc))).const_mul_atTop (by positivity)
  exact hg.eventually (eventually_ge_atTop _)

theorem two_sided (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (hr : 1 ≤ r) (h : ChainLaw μ) {u : (Fin r → ℝ) → ℝ}
    (hf : Continuous u) (hb : ∀ y, |u y| ≤ 1) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop,
      ((windowExceptions n f c ε u (∫ y, u y ∂μ)).card:ℝ) ≤
        3*((sets n f).card*exp (-a*(layer c n:ℝ)^2)) := by
  let v := fun y => (-1:ℝ)*u y
  have hv : Continuous v := continuous_const.mul hf
  have hb' (y) : |v y| ≤ 1 := by simpa [v] using hb y
  obtain ⟨a,ha,h1⟩ := upper_test hc hl hu hr h hf hb he
  obtain ⟨d,hd,h2⟩ := upper_test hc hl hu hr h hv hb' he
  let z := min (min a d) (c/8)
  have hz : 0 < z := by unfold z; positivity
  refine ⟨z,hz,?_⟩
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (layer_limit hc))
  filter_upwards [h1,h2,long_enough hc r,gap_limit hc hl hu (by norm_num : (0:ℝ)<1/2),
    ht.eventually (eventually_ge_atTop 1)] with n hu1 hu2 hlen hg hk
  let K := layer c n
  let E := (sets n f).card*exp (-z*(K:ℝ)^2)
  let S := (sets n f).filter (fun A => c/4*(K:ℝ)^2 ≤ gaps A)
  let T := fun w : (Fin r → ℝ) → ℝ => S.filter (fun A =>
    (∫ y, w y ∂μ)+ε < average K w (code A).2)
  have hh (w) (A) (hA : A ∈ T w) := mem_filter.mp (show A ∈ S from (mem_filter.mp hA).1)
  have hmono (b : ℝ) (h : z ≤ b) : (sets n f).card*exp (-b*(K:ℝ)^2) ≤ E :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg _))) (Nat.cast_nonneg _)
  have hU : ((T u).card:ℝ) ≤ E := (hu1 (T u) (fun A ha => (hh u A ha).1)
    (fun A ha => (hh u A ha).2) (fun A ha => (mem_filter.mp ha).2)).trans
    (hmono a ((min_le_left _ _).trans (min_le_left _ _)))
  have hV : ((T v).card:ℝ) ≤ E := (hu2 (T v) (fun A ha => (hh v A ha).1)
    (fun A ha => (hh v A ha).2) (fun A ha => (mem_filter.mp ha).2)).trans
    (hmono d ((min_le_left _ _).trans (min_le_right _ _)))
  have hG : ((gapExceptions n f c (1/2)).card:ℝ) ≤ E := by
    apply hg.trans
    apply le_trans _ (hmono (c/8) (min_le_right _ _))
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [exp_le_exp]
    change 1 ≤ log (layer c n) at hk
    linarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ c*(layer c n:ℝ)^2 by positivity)]
  have hsub : windowExceptions n f c ε u (∫ y, u y ∂μ) ⊆
      gapExceptions n f c (1/2) ∪ (T u ∪ T v) := by
    intro A ha
    obtain ⟨hm,hbad⟩ := mem_filter.mp ha
    by_cases hx : c/4*(K:ℝ)^2 ≤ gaps A
    · have hs : A ∈ S := mem_filter.mpr ⟨hm,hx⟩
      have hge : r ≤ gaps A := Nat.cast_le (α:=ℝ) |>.mp (hlen.trans hx)
      have hd := hbad.resolve_left (not_lt.mpr hge)
      apply mem_union_right
      rcases lt_abs.mp hd with hpos|hneg
      · exact mem_union_left _ (mem_filter.mpr ⟨hs,by unfold K; linarith⟩)
      · apply mem_union_right
        apply mem_filter.mpr
        refine ⟨hs,?_⟩
        unfold v K
        rw [integral_const_mul,average_mul]
        linarith
    · apply mem_union_left
      apply mem_filter.mpr
      refine ⟨hm,?_⟩
      apply lt_abs.mpr
      right
      unfold K at hx
      linarith
  have ht := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have ht' := Nat.cast_le (α:=ℝ) |>.mpr ht
  rw [Nat.cast_add,Nat.cast_add] at ht'
  change _ ≤ 3*E
  linarith

end
end RulerInterval
#print axioms RulerInterval.two_sided
