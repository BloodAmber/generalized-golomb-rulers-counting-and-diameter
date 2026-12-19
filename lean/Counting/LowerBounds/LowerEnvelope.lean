import Counting.Interval.IntervalAsymptotic

namespace RulerInterval
open Real Filter Topology
noncomputable section

def LinearLower (f : ℕ → ℕ) (c : ℝ) : Prop :=
  ∃ A α : ℝ, 0 ≤ A ∧ 0 < α ∧ ∀ᶠ i : ℕ in atTop, c*i-A*(i:ℝ)^(1-α) ≤ (f i:ℝ)

def cutoff (K : ℕ) : ℕ := ⌈(K:ℝ)^(1/2:ℝ)⌉₊
def slack (γ : ℝ) (K : ℕ) : ℝ := (K:ℝ)^(-γ)

lemma grow {α : ℝ} (ha : 0 < α) :
    Tendsto (fun K : ℕ => (K:ℝ)^α) atTop atTop :=
  (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop

lemma lower_envelope {f : ℕ → ℕ} {c : ℝ} (hf : LinearLower f c) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1/8 ∧ ∀ᶠ K : ℕ in atTop,
      ∀ i, cutoff K ≤ i → (c-slack γ K)*i ≤ (f i:ℝ) := by
  obtain ⟨A,α,ha,hα,hf⟩ := hf
  let γ := min (α/4) (1/8)
  have hg : 0 < γ := by unfold γ; positivity
  have hr : 0 < 1/2*α-γ := by linarith [show γ ≤ α/4 from min_le_left _ _]
  refine ⟨γ,hg,min_le_right _ _,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  filter_upwards [(grow hr).eventually (eventually_ge_atTop A),
    (grow (by norm_num : (0:ℝ)<1/2)).eventually (eventually_ge_atTop (N+1:ℝ)),
    eventually_ge_atTop 1] with K hk hn hK
  intro i hi
  have hp : 0 < (K:ℝ) := by positivity
  have hle : (K:ℝ)^(1/2:ℝ) ≤ i := (Nat.le_ceil _).trans (Nat.cast_le.mpr hi)
  have hi' : 0 < (i:ℝ) := lt_of_lt_of_le (by positivity) hle
  have hni : N ≤ i := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
  have hh : A ≤ slack γ K*(i:ℝ)^α := by
    refine hk.trans ?_
    rw [sub_eq_neg_add,rpow_add hp, rpow_mul hp.le]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hle hα.le) (by positivity)
  apply le_trans _ (hN i hni)
  have ht := mul_le_mul_of_nonneg_right hh (rpow_nonneg hi'.le (1-α))
  rw [mul_assoc,← rpow_add hi',show α+(1-α)=1 by ring,rpow_one] at ht
  linarith

end
end RulerInterval
#print axioms RulerInterval.lower_envelope
