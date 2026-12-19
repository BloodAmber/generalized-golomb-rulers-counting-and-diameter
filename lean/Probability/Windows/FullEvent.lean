import Probability.Windows.IntervalCoarse

noncomputable section
namespace RulerInterval
open Finset Classical Real Filter
variable {r K n : ℕ} {c ε : ℝ} {f : ℕ → ℕ} {α : Type} [Fintype α]

def fullExceptions (n : ℕ) (f : ℕ → ℕ) (c ε : ℝ) (r : ℕ) :=
  (sets n f).filter fun A => gaps A < r ∨ ∃ S : Set (Fin r → ℕ),
    ε < |windowTest (S.indicator (fun _ => 1)) A -
      roundedMean (layer c n) (S.indicator (fun _ => 1))|

lemma window_mono (hr : 1 ≤ r) {u v : (Fin r → ℕ) → ℝ}
    (h : ∀ w, u w ≤ v w) (A : Finset ℕ) : windowTest u A ≤ windowTest v A := by
  unfold windowTest
  split
  · exact h _
  next hl =>
    have hg : r ≤ (code A).2.length := by rw [word_len]; omega
    rw [empiricalRaw_eq hr hg,empiricalRaw_eq hr hg]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h _) (by positivity)

lemma full_subset (hr : 1 ≤ r) (label : (Fin r → ℕ) → α)
    (h : ∀ (w : Fin r → Fin (layer c n+1)) (v : Fin r → ℕ),
      label v = label (fun i => (w i).val+1) → v = fun i => (w i).val+1) :
    fullExceptions n f c ε r ⊆ tvExceptions n f c ε label := by
  intro A ha
  obtain ⟨ha,hbad⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨ha,hbad.imp_right ?_⟩
  rintro ⟨S,hs⟩
  let L := univ.filter fun a => ∀ v, label v = a → v ∈ S
  let U := univ.filter fun a => ∃ v ∈ S, label v = a
  let u := S.indicator (fun _ => (1:ℝ))
  have hl (v) : eventTest label L v ≤ u v := by
    unfold eventTest u
    split
    next hh => rw [Set.indicator_of_mem ((mem_filter.mp hh).2 v rfl)]
    · simp [Set.indicator]; split <;> norm_num
  have hu (v) : u v ≤ eventTest label U v := by
    by_cases hv : v ∈ S
    · have hm : label v ∈ U := mem_filter.mpr ⟨mem_univ _,v,hv,rfl⟩
      simp [u,hv,eventTest,hm]
    · simp [u,hv,eventTest]; split <;> norm_num
  have he (B : Finset α) (hb : B = L ∨ B = U) :
      roundedMean (layer c n) (eventTest label B) = roundedMean (layer c n) u := by
    apply sum_congr rfl
    intro w _
    let x := fun i => (w i).val+1
    have hm : label x ∈ B ↔ x ∈ S := by
      rcases hb with rfl|rfl
      · exact ⟨fun hx => (mem_filter.mp hx).2 x rfl,fun hx =>
          mem_filter.mpr ⟨mem_univ _,fun v hv => (h w v hv).symm ▸ hx⟩⟩
      · constructor
        · intro hx
          obtain ⟨v,hv,hh⟩ := (mem_filter.mp hx).2
          exact (show v = x from h w v hh) ▸ hv
        · exact fun hx => mem_filter.mpr ⟨mem_univ _,x,hx,rfl⟩
    change _ * eventTest label B x = _ * u x
    simp [eventTest,u,Set.indicator,hm]
  change ε < |windowTest u A - roundedMean (layer c n) u| at hs
  rcases lt_abs.mp hs with hp|hp
  · refine ⟨U,?_⟩
    rw [he U (Or.inr rfl)]
    apply lt_abs.mpr
    left
    linarith [window_mono hr hu A]
  · refine ⟨L,?_⟩
    rw [he L (Or.inl rfl)]
    apply lt_abs.mpr
    right
    linarith [window_mono hr hl A]

def singleLabel (K : ℕ) (w : Fin 1 → ℕ) : Fin (K+3) :=
  ⟨min (w 0) (K+2),by omega⟩

theorem one_gap_tv (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      ((fullExceptions n f c ε 1).card:ℝ)/(sets n f).card ≤
        3*exp (-a*(layer c n:ℝ)^2) := by
  obtain ⟨z₀,h⟩ := flexible_tv hc hl hu he
  let b := min ε 1/400
  have hb : 0 < b := by unfold b; positivity
  let z := max z₀ (1/b)
  have hz : 0 < z := lt_of_lt_of_le (by positivity : 0 < 1/b) (le_max_right _ _)
  have h1 : (1:ℝ) ≤ b*z := by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp (le_max_right _ _)
  refine ⟨c/z^2,by positivity,?_⟩
  have ht : Tendsto (fun n => (layer c n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (layer_limit hc)
  filter_upwards [h,(width_top.comp (layer_limit hc)).eventually (eventually_ge_atTop z),
    ht.eventually (eventually_ge_atTop (max (3:ℝ) (2*z^2/c)))] with n htv hw hk
  let K := layer c n
  obtain ⟨hk1,hk2⟩ := max_le_iff.mp (show max (3:ℝ) (2*z^2/c) ≤ K from hk)
  have hcard : (Fintype.card (Fin (K+3)):ℝ) ≤ c*(K:ℝ)^2/z^2 := by
    rw [Fintype.card_fin,le_div_iff₀ (by positivity)]
    push_cast
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hk2)
      (Nat.cast_nonneg (α:=ℝ) K),mul_le_mul_of_nonneg_right hk1 (sq_nonneg z)]
  have hs : fullExceptions n f c ε 1 ⊆ tvExceptions n f c ε (singleLabel K) := by
    apply full_subset le_rfl
    intro w v hv
    have hh := congrArg Fin.val hv
    change min (v 0) (K+2) = min ((w 0).val+1) (K+2) at hh
    funext i
    rw [Subsingleton.elim i 0]
    have hh' : (w 0).val < K+1 := (w 0).isLt
    omega
  have hh := htv z (le_max_left _ _) hw 1 le_rfl (by simpa using h1) _ (singleLabel K) hcard
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs))
    (by positivity : 0 ≤ ((sets n f).card:ℝ))).trans (hh.trans_eq ?_)
  congr 2
  ring

end RulerInterval
#print axioms RulerInterval.one_gap_tv
#print axioms RulerInterval.full_subset
