import Probability.Markov.SeedStep

noncomputable section
open Classical LMScale Filter Finset Real Topology
namespace Marks

def Represents (m : ℕ) (pick : Rule) :=
  (sample m pick).Nonempty ∧
  Set.BijOn (toSets ∘ @codeClass m (index m)) (↑(sample m pick)) (rulers m)

lemma eventually_represents :
    ∀ᶠ m in atTop, ∀ pick : Rule, (∀ A ∈ rulers m, pick A ∈ A) → Represents m pick := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp index_limit)
  filter_upwards [index_limit.eventually (eventually_ge_atTop 30),
    hlog.eventually (eventually_ge_atTop 12000000)] with m hk hl
  intro pick hp
  have h := decomposition m
  have hpos := (entropy_gap h.1 hk hl).1
  have hc := chosen_covers h hk hl hp
  exact ⟨card_pos.mp ((Nat.cast_pos.mp hpos).trans_le ((card_le_card hc).trans card_image_le)),
    ruler_bij h hk hl hp⟩

lemma fraction {A : Type} {S T : Finset A} {z : ℝ} (hs : S.Nonempty)
    (h : (T.card:ℝ) ≤ 2*(S.card*exp (-z))) :
    (T.card:ℝ)/S.card ≤ 2*exp (-z) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hs.card_pos)]
  exact h.trans_eq (by ring)

theorem window_probability {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ → ℕ, (∀ᶠ m in atTop, 1 ≤ r m) →
      Tendsto (fun m => (r m:ℝ)/(m:ℝ)^((3:ℝ)/40)) atTop (𝓝 0) →
      ∀ᶠ m in atTop, ∃ hrm : r m ≤ m,
        ∀ pick : Rule, (∀ A ∈ rulers m, pick A ∈ A) →
        Represents m pick ∧
        ∀ f : Test m (r m) (Fin (index m+1)), (∀ w, |f w| ≤ 1) →
        let S := sample m pick
        ((S.filter (fun x => ε < |empirical hrm f x - forecast f|)).card:ℝ)/S.card
          ≤ 2*exp (-(c*m/r m)) := by
  obtain ⟨c,hc,h⟩ := exponential_windows he
  refine ⟨c,hc,?_⟩
  intro r hr hl
  filter_upwards [h r hr hl,eventually_represents] with m hm hb
  obtain ⟨hrm,ht⟩ := hm
  refine ⟨hrm,?_⟩
  intro pick hp
  exact ⟨hb pick hp,fun f hf => fraction (hb pick hp).1 (ht pick hp f hf)⟩

theorem continuous_probability (n : ℕ) {f : (Fin (n+1) → ℝ) → ℝ} (hf : Continuous f)
    {M : ℝ} (hp : 0 < M) (hb : ∀ y, |f y| ≤ M)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop, ∃ hrm : n+1 ≤ m,
      ∀ pick : Rule, (∀ A ∈ rulers m, pick A ∈ A) →
      Represents m pick ∧
      let S := sample m pick
      ((S.filter (fun x => ε < |empirical hrm (avgTest m (index m) f) x -
        ∫ y, f y ∂chain n|)).card:ℝ)/S.card ≤ 2*exp (-(c*m)) := by
  obtain ⟨c,hc,h⟩ := continuous_test n hf hp hb he
  refine ⟨c,hc,?_⟩
  filter_upwards [h,eventually_represents] with m hm hb'
  obtain ⟨hrm,ht⟩ := hm
  refine ⟨hrm,?_⟩
  intro pick hpi
  exact ⟨hb' pick hpi,fraction (hb' pick hpi).1 (ht pick hpi)⟩

#print axioms window_probability
#print axioms continuous_probability
end Marks
