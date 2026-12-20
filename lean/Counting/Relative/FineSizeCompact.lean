import Counting.Relative.FineSpanLaw

noncomputable section
namespace RulerInterval.Relative.Fine
open Greedy Finset Real Filter Layers.Scale
open scoped Topology
variable {K n H m S L D : ℕ}
open Layers Marks
open scoped Classical
open MarkTilt
variable {r : ℕ → ℕ} {d ε v w : ℝ}
variable {E : Set ℝ}

def depthAt (n r : ℕ) := gapDeficit (layer 1 n) (r+2)

lemma depth_limit (r : ℕ → ℕ) (h : Tendsto (fun n => depthAt n (r n)) atTop (𝓝 d)) :
    Tendsto (fun n => gapDeficit (layer 1 n) (r n)) atTop (𝓝 d) := by
  have ht := h.add ((MarkTilt.extra.comp (layer_limit one_pos)).const_mul 2)
  rw [mul_zero,add_zero] at ht
  apply ht.congr
  intro n
  simp only [Function.comp_apply,depthAt,gapDeficit,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem compact_sizes (hc : IsCompact E) {P : ℕ → ℕ → Prop}
    (h : ∀ d ∈ E, ∀ r : ℕ → ℕ, Tendsto (fun n => depthAt n (r n)) atTop (𝓝 d) →
      ∀ᶠ n in atTop, P n (r n)) :
    ∀ᶠ n in atTop, ∀ r, depthAt n r ∈ E → P n r := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hn
  push_neg at hbad
  choose m hm hm' using hbad
  obtain ⟨d,hd,ψ,hψ,ht⟩ := hc.tendsto_subseq (x:=fun i => depthAt (φ i) (m i)) hm
  let f := φ ∘ ψ
  have hf : StrictMono f := hφ.comp hψ
  let a := fun n => Critical.target d (layer 1 n)
  let r := Function.extend f (m ∘ ψ) a
  have he (i : ℕ) : r (f i) = m (ψ i) := hf.injective.extend_apply _ _ _
  have ha : Tendsto (fun n => depthAt n (a n)) atTop (𝓝 d) :=
    shifted_size (r:=a) ((Critical.target_limit d).comp (layer_limit one_pos)) (j:=fun _ => 2)
      (by simpa [div_eq_mul_inv] using MarkTilt.extra.const_mul 2)
  have hr : Tendsto (fun n => depthAt n (r n)) atTop (𝓝 d) := by
    apply Metric.tendsto_nhds.mpr
    intro t ht'
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht t ht')
    filter_upwards [eventually_ge_atTop (f N),Metric.tendsto_nhds.mp ha t ht'] with n hn' h1
    by_cases hx : ∃ i, f i = n
    · obtain ⟨i,rfl⟩ := hx
      rw [he]
      exact hN i (hf.le_iff_le.mp hn')
    rw [show r n = a n from Function.extend_apply' _ _ _ hx]
    exact h1
  obtain ⟨i,hi⟩ := (hf.tendsto_atTop.eventually (h d hd r hr)).exists
  rw [he] at hi
  exact hm' (ψ i) hi

end RulerInterval.Relative.Fine
#print axioms RulerInterval.Relative.Fine.compact_sizes
