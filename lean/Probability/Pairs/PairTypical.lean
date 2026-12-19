import Probability.Pairs.PairLaw

noncomputable section
namespace RulerInterval.Pairs
open Real Filter Finset RulerMixing Topology Classical Rounding
variable {c : ℝ} {f : ℕ → ℕ}

abbrev Sample := ℕ × Finset ℕ

def bad (f : ℕ → ℕ) (S : Set Sample) (n : ℕ) :=
  (sets n f).filter fun A => (n,A) ∉ S

lemma mem_bad {S : Set Sample} {n : ℕ} {A : Finset ℕ} :
    A ∈ bad f S n ↔ A ∈ sets n f ∧ (n,A) ∉ S := mem_filter

def typical (c : ℝ) (f : ℕ → ℕ) : Filter Sample where
  sets := {S | ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ᶠ n in atTop,
    ((bad f S n).card:ℝ)/(sets n f).card ≤ C*exp (-a*(layer c n:ℝ)^2)}
  univ_sets := by
    refine ⟨1,0,one_pos,le_rfl,Eventually.of_forall fun n => ?_⟩
    simp [bad]
  sets_of_superset := by
    rintro S T ⟨a,C,ha,hC,h⟩ hst
    refine ⟨a,C,ha,hC,?_⟩
    filter_upwards [h] with n hn
    refine le_trans ?_ hn
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    exact card_le_card fun A ha => mem_filter.mpr
      ⟨(mem_filter.mp ha).1,fun hh => (mem_filter.mp ha).2 (hst hh)⟩
  inter_sets := by
    rintro S T ⟨a,C,ha,hC,h⟩ ⟨b,D,hb,hD,g⟩
    refine ⟨min a b,C+D,by positivity,by positivity,?_⟩
    filter_upwards [h,g] with n hn gn
    have hs : bad f (S ∩ T) n ⊆ bad f S n ∪ bad f T n := by
      intro A ha
      obtain ⟨ha,hst⟩ := mem_bad.mp ha
      by_cases hh : (n,A) ∈ S
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,fun ht => hst ⟨hh,ht⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,hh⟩)
    have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
    rw [Nat.cast_add] at hc
    refine (div_le_div_of_nonneg_right hc (Nat.cast_nonneg (sets n f).card)).trans ?_
    rw [add_div,add_mul]
    apply (add_le_add hn gn).trans
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left a b)) (sq_nonneg _))) hC
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right a b)) (sq_nonneg _))) hD

def seriesAt (c s : ℝ) (x : Sample) :=
  observed (layer c x.1) (fun j => s^j) (revWord x.2) / (refTotalDeg (layer c x.1):ℝ)

theorem pgf_limit (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (seriesAt c s) (typical c f) (𝓝 (exp (-c*(1-s)))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht (k : ℕ) : s^k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨pow_nonneg hs.1 _,pow_le_one₀ hs.1 hs.2⟩
  obtain ⟨a,ha,hh⟩ := occupancy hc hl hu (show 0 < ε/8 by positivity)
  refine ⟨a,4,ha,by norm_num,?_⟩
  filter_upwards [hh,(layer_limit hc).eventually
    (pgf_baseline hc hl hu (show 0 < ε/2 by positivity))] with n h hbase
  refine le_trans ?_ (h _ ht)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro A ha'
  obtain ⟨ha',hb⟩ := mem_filter.mp ha'
  refine mem_filter.mpr ⟨ha',?_⟩
  let K := layer c n
  have hz : ((K:ℝ)+1)^2 ≤ 2*(refTotalDeg K:ℝ) := by exact_mod_cast total_lower K
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (refTotalDeg_pos K)
  by_contra! hbad
  apply hb
  change dist (observed K (fun j => s^j) (revWord A)/(refTotalDeg K:ℝ)) (exp (-c*(1-s))) < ε
  rw [Real.dist_eq,div_sub' hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  refine (abs_sub_le _ (baseline K f (fun j => s^j)) _).trans_lt ?_
  have hd : (K:ℝ)^2 ≤ 2*(refTotalDeg K:ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) K]
  have hh' := mul_le_mul_of_nonneg_left hd he.le
  have hp' := mul_pos he hp
  unfold K at *
  linarith [hbase s hs]

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.pgf_limit
