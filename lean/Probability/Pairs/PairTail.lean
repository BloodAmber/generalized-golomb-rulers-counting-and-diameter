import Probability.Pairs.PairBudget
import Probability.Windows.WindowUpper

noncomputable section
namespace RulerInterval.Pairs
open Finset Real Filter Classical
variable {f : ℕ → ℕ} {c ε : ℝ}

def large (n : ℕ) (f : ℕ → ℕ) (c ε : ℝ) (F : List ℕ → ℕ → ℝ) :=
  (sets n f).filter fun A =>
    c/4*(layer c n:ℝ)^2 ≤ gaps A ∧ (gaps A:ℝ) ≤ c*(layer c n:ℝ)^2 ∧
    ε*(layer c n:ℝ)^2 ≤ innovation (layer c n) F (revWord A)

lemma large_tail (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, ∀ F : List ℕ → ℕ → ℝ, (∀ g x, |F g x| ≤ 1) →
      ((large n f c ε F).card:ℝ) ≤ (sets n f).card*exp (-a*(layer c n:ℝ)^2) := by
  let t := min (1/4) (ε/c/16)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/4 := min_le_left _ _
  have hv : 16*t ≤ ε/c := by linarith [show t ≤ ε/c/16 from min_le_right _ _]
  have hd : 0 < t^2/4 := by positivity
  have hd' : t^2/4 ≤ 1 := by nlinarith
  refine ⟨c*(t^2/4),by positivity,?_⟩
  filter_upwards [family_rate hc hl hu hd hd',(layer_limit hc).eventually
    (eventually_gt_atTop 0)] with n h hk F hb
  have hp : 0 < (layer c n:ℝ) := Nat.cast_pos.mpr hk
  apply h _ (filter_subset _ _) _ F hb t ht.le ht'
  · intro A ha
    obtain ⟨ha1,ha2,ha3⟩ := (mem_filter.mp ha).2
    apply profit hc ht ha1 hv
    refine le_trans (mul_le_mul_of_nonneg_left ha2 (by positivity : 0 ≤ ε/c)) ?_
    rw [← mul_assoc,div_mul_cancel₀ _ hc.ne']
    exact ha3
  · intro A ha
    have hg : 0 < (gaps A:ℝ) := lt_of_lt_of_le (by positivity) (mem_filter.mp ha).2.1
    have := Nat.cast_pos.mp hg
    unfold gaps at this
    exact card_pos.mp (by omega)

lemma neg_strategy (K : ℕ) (F : List ℕ → ℕ → ℝ) (g : List ℕ) :
    innovation K (-F) g = -innovation K F g := by
  induction g with
  | nil => simp [innovation]
  | cons x g ih =>
    rw [innovation,innovation,ih]
    simp [forecastRow,sum_neg_distrib]
    ring

def exceptions (n : ℕ) (f : ℕ → ℕ) (c ε : ℝ) (u : ℕ → ℝ) :=
  (sets n f).filter fun A =>
    ε*(layer c n:ℝ)^2 <
      |observed (layer c n) u (revWord A) - baseline (layer c n) f u|

lemma cover {n : ℕ} (hc : 0 < c) (he : 0 < ε) {b : ℝ}
    (hb : b ≤ 1/2) (hb' : b*c ≤ ε/2)
    (hbudget : (∑ y : Fin (layer c n+1), (f (y.val+1):ℝ)) + 1 ≤
      (c/2+ε/4)*(layer c n:ℝ)^2)
    {u : ℕ → ℝ} (ht : ∀ k, u k ∈ Set.Icc (0:ℝ) 1) :
    let F := strategy (layer c n) f u
    exceptions n f c ε u ⊆ gapExceptions n f c b ∪ large n f c (ε/4) (outside (layer c n))
      ∪ large n f c (ε/4) F ∪ large n f c (ε/4) (-F) := by
  intro F A ha
  obtain ⟨ha,herr⟩ := mem_filter.mp ha
  by_contra hn
  simp only [mem_union] at hn
  push_neg at hn
  obtain ⟨⟨⟨hg,hout⟩,hpos⟩,hneg⟩ := hn
  let K := layer c n
  have hgap : |(gaps A:ℝ)-c*(K:ℝ)^2/2| ≤ b*(c*(K:ℝ)^2/2) :=
    le_of_not_gt (fun h => hg (mem_filter.mpr ⟨ha,h⟩))
  have h1 := (abs_le.mp hgap).1
  have h2 := (abs_le.mp hgap).2
  have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ c*(K:ℝ)^2 by positivity)
  have hlo : c/4*(K:ℝ)^2 ≤ gaps A := by linarith
  have hhi : (gaps A:ℝ) ≤ c*(K:ℝ)^2 := by linarith
  have hsmall (G : List ℕ → ℕ → ℝ) (h : A ∉ large n f c (ε/4) G) :
      innovation K G (revWord A) < ε/4*(K:ℝ)^2 :=
    lt_of_not_ge (fun hh => h (mem_filter.mpr ⟨ha,hlo,hhi,hh⟩))
  have ho := hsmall _ hout
  have hp := hsmall _ hpos
  have hm := hsmall _ hneg
  rw [neg_strategy] at hm
  have hab : |innovation K F (revWord A)| ≤ ε/4*(K:ℝ)^2 :=
    abs_le.mpr ⟨by linarith,hp.le⟩
  have hne : A.Nonempty := by
    have hk : 0 < (K:ℝ)^2 := pos_of_mul_pos_right (by linarith only [hp,hm] :
        0 < ε/4*(K:ℝ)^2) (by positivity)
    have hg' : 0 < (gaps A:ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hk) hlo
    have := Nat.cast_pos.mp hg'
    unfold gaps at this
    exact card_pos.mp (by omega)
  have ha' := approx (K:=K) ht _ (visits_bound ha hne)
  have hu := unused_le K f (revWord A)
  rw [word_length] at hu
  unfold F K at *
  linarith [mul_le_mul_of_nonneg_right hb' (sq_nonneg (layer c n:ℝ))]

end RulerInterval.Pairs
#print axioms RulerInterval.Pairs.large_tail
#print axioms RulerInterval.Pairs.cover
