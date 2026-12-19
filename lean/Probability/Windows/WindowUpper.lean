import Counting.LowerBounds.FamilyRate
import Probability.Windows.WindowGain
namespace RulerInterval
open Real Filter Topology Finset MeasureTheory Marks
noncomputable section
variable {c ε : ℝ} {f : ℕ → ℕ} {r : ℕ}
variable {μ : Measure (Fin r → ℝ)} [IsProbabilityMeasure μ]

lemma word_len (A : Finset ℕ) : (code A).2.length = gaps A := by
  simpa only [revWord,List.length_reverse] using word_length A

lemma profit {m k t v z : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hm : c/4*k^2 ≤ m) (hv : 16*t ≤ v) (hz : v*m ≤ z) :
    5*c*(t^2/4)*k^2 ≤ t*z-m*(8*t^2+2*(t^2/4)) := by
  have hp : 0 ≤ m := le_trans (by positivity) hm
  have hh := (mul_le_mul_of_nonneg_right hv hp).trans hz
  linarith [mul_le_mul_of_nonneg_left hh ht.le,
    mul_le_mul_of_nonneg_left hm (sq_nonneg t),show 0 ≤ c*t^2*k^2 by positivity]

theorem upper_test (hc : 0 < c) (hl : LinearLower f c) (hu : LinearUpper f c)
    (hr : 1 ≤ r) (h : ChainLaw μ) {u : (Fin r → ℝ) → ℝ}
    (hf : Continuous u) (hb : ∀ y, |u y| ≤ 1) (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Finset ℕ), S ⊆ sets n f →
      (∀ A ∈ S, c/4*(layer c n:ℝ)^2 ≤ gaps A) →
      (∀ A ∈ S, (∫ y, u y ∂μ)+ε < average (layer c n) u (code A).2) →
      (S.card:ℝ) ≤ (sets n f).card*exp (-a*(layer c n:ℝ)^2) := by
  let b := ∫ y, u y ∂μ
  obtain ⟨p,hp,hp'⟩ := horizon_limit h hf hb (show 0 < ε/4 by positivity)
  let t := min (1/4) (ε/(2*p)/16)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/4 := min_le_left _ _
  have hv : 16*t ≤ ε/(2*p) := by linarith [show t ≤ ε/(2*p)/16 from min_le_right _ _]
  have hd : 0 < t^2/4 := by positivity
  have hd' : t^2/4 ≤ 1 := by nlinarith
  refine ⟨c*(t^2/4),mul_pos hc hd,?_⟩
  have hg : Tendsto (fun n => c/4*(layer c n:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp (layer_limit hc))).const_mul_atTop (by positivity)
  filter_upwards [family_rate hc hl hu hd hd',(layer_limit hc).eventually hp',
    hg.eventually (eventually_ge_atTop (r:ℝ)),
    hg.eventually (eventually_ge_atTop (((r:ℝ)*|b+ε|+2*p)/(ε/4)))]
    with n hrate hpred hlen hsize
  intro S hs hm hbad
  have hlong (A) (ha : A ∈ S) : r ≤ gaps A := Nat.cast_le (α:=ℝ) |>.mp (hlen.trans (hm A ha))
  have hn (A) (ha : A ∈ S) : A.Nonempty := by
    have h1 := hlong A ha
    unfold gaps at h1
    exact card_pos.mp (by omega)
  apply hrate S hs hn _ (strategy_bound (layer c n) hp
    (block_bound (f:=scaled (layer c n) u) (fun _ => hb _))) t ht.le ht'
  intro A ha
  have hsz := (div_le_iff₀' (show 0 < ε/4 by positivity)).mp (hsize.trans (hm A ha))
  have hh := gain hp hb he hpred (g:=(code A).2) hr
    (by rw [word_len]; exact hlong A ha) (by rw [word_len]; exact hsz) (hbad A ha)
  rw [word_len] at hh
  exact profit hc ht (hm A ha) hv hh

end
end RulerInterval
#print axioms RulerInterval.upper_test
