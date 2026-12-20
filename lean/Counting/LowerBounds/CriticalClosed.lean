import Counting.LowerBounds.CriticalSides
import Counting.LowerBounds.CriticalPoint

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

variable {v w : ℝ} {E : Set ℝ}
open scoped Classical

lemma left_family (hf : Profile f s) (hE : IsClosed E) (hv : 0 ≤ v) (hw : v < w)
    (he : ∀ x ∈ E, 0 ≤ x → w ≤ rateFn x) :
    ∀ᶠ n in atTop, ∀ S : Finset (Finset ℕ), S ⊆ sets n f →
      (∀ A ∈ S, shifted s (layer 1 n) A ∈ E ∧ shifted s (layer 1 n) A ≤ π^2/6) →
      (S.card:ℝ) ≤ (sets n f).card * exp (-v*size (layer 1 n)) := by
  by_cases hl : v < π^2/6
  · obtain ⟨y,hy,hy',hr,hcut⟩ := left_cut hv hw hl
    filter_upwards [Critical.deviations hf hy hr] with n h
    intro S hs hb
    apply h S hs
    intro A ha
    obtain ⟨h1,h2⟩ := hb A ha
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy'.le)
      (sub_nonpos.mpr (hcut _ h2 (he _ h1)))
  have hz : 0 < π^2/6 := by positivity
  have hn : (0:ℝ) ∈ Eᶜ := by
    intro h
    have ht := he 0 h le_rfl
    rw [rateFn,Real.sqrt_zero,zero_sub,neg_sq,Real.sq_sqrt hz.le] at ht
    linarith
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hE.isOpen_compl _ hn
  let c := 1+(v+1)/δ
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  have hh : π^2/6/c ≤ π^2/6 := div_le_self hz.le hc
  have ht : v < π^2/6+(1-c)*(-δ)-π^2/6/c := by
    have heq : (1-c)*(-δ) = v+1 := by unfold c; field_simp; ring
    rw [heq]
    linarith only [hh]
  filter_upwards [Critical.tail hf (zero_lt_one.trans_le hc) ht] with n h
  intro S hs hb
  apply h S hs
  intro A ha
  obtain ⟨h1,h2⟩ := hb A ha
  let x := shifted s (layer 1 n) A
  have hx : x < 0 := by
    apply lt_of_not_ge
    intro hnon
    have hu := he x h1 hnon
    unfold rateFn at hu
    have hm : √x ≤ √(π^2/6) := Real.sqrt_le_sqrt h2
    nlinarith [Real.sq_sqrt hz.le,Real.sqrt_nonneg x]
  have hu : x ≤ -δ := by
    apply le_of_not_gt
    intro h'
    have ha : x ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_neg hx]
      linarith
    exact hsub ha h1
  exact mul_le_mul_of_nonpos_left hu (by linarith)

def event (f : ℕ → ℕ) (s : ℝ) (n : ℕ) (E : Set ℝ) :=
  (sets n f).filter fun A => shifted s (layer 1 n) A ∈ E

theorem closed_upper (hf : Profile f s) (hE : IsClosed E) (hv : 0 ≤ v) (hw : v < w)
    (he : ∀ x ∈ E, 0 ≤ x → w ≤ rateFn x) :
    ∀ᶠ n in atTop, ((event f s n E).card:ℝ) ≤
      2*(sets n f).card * exp (-v*size (layer 1 n)) := by
  obtain ⟨y,hy,hr,hcut⟩ := right_cut hv hw
  have hp : 0 < π^2/6 := by positivity
  filter_upwards [left_family hf hE hv hw he,Critical.deviations hf (hp.trans hy) hr] with n h1 h2
  let S := event f s n E
  let P := fun A => shifted s (layer 1 n) A ≤ π^2/6
  have hs : S ⊆ sets n f := filter_subset _ _
  have hl := h1 (S.filter P) ((filter_subset _ _).trans hs) (by
    intro A ha
    obtain ⟨hx,hu⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp hx).2,hu⟩)
  have hu := h2 (S.filter fun A => ¬P A) ((filter_subset _ _).trans hs) (by
    intro A ha
    obtain ⟨hx,hu⟩ := mem_filter.mp ha
    have ht := (not_le.mp hu).le
    exact mul_nonneg (sub_nonneg.mpr hy.le)
      (sub_nonneg.mpr (hcut _ ht (he _ (mem_filter.mp hx).2 (hp.le.trans ht)))))
  have heq := show (S.filter P).card + (S.filter fun A => ¬P A).card = S.card by
    simpa using sum_filter_add_sum_filter_not S P (fun _ => (1:ℕ))
  rw [← show (S.filter P).card + (S.filter fun A => ¬P A).card = (event f s n E).card from heq,Nat.cast_add]
  linarith only [hl,hu]

end RulerInterval.Critical
#print axioms RulerInterval.Critical.closed_upper
