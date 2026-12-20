import Counting.LowerBounds.CriticalMaximum
import Counting.LowerBounds.CriticalPoint
import Counting.LowerBounds.CriticalTypical

noncomputable section
namespace RulerInterval.Critical
open Finset Filter Real Layers Layers.Scale
open scoped Topology
variable {a b D p r s t : ℝ} {N K n : ℕ} {f : ℕ → ℕ} {q : ℕ → ℝ}
open MarkTilt
variable {d : ℝ} {m : ℕ → ℕ}

open Deletion
open scoped Classical

def missing (f : ℕ → ℕ) (n j : ℕ) :=
  ((maximum f n:ℝ)-j)/widthAt n

lemma missing_eq (f : ℕ → ℕ) (n j : ℕ) :
    missing f n j = gapDeficit (layer 1 n) j - gapDeficit (layer 1 n) (maximum f n) := by
  unfold missing widthAt gapDeficit
  rw [← sub_div]
  ring

theorem distance_probability (hf : Profile f s) (hd : 0 < d)
    (hm : Tendsto (fun n => missing f n (m n+1)) atTop (𝓝 d)) :
    Tendsto (fun n => log (((fixed n f (m n)).card:ℝ)/(sets n f).card) /
      size (layer 1 n)) atTop (𝓝 (-(√d-√(π^2/6))^2)) := by
  have ht := (hm.add (maximum_limit hf)).add (extra.comp (layer_limit one_pos))
  rw [add_zero] at ht
  have hh : Tendsto (fun n => gapDeficit (layer 1 n) (m n)) atTop (𝓝 (d+ -s/6)) := by
    apply ht.congr
    intro n
    dsimp only [Function.comp_apply]
    rw [missing_eq,sub_add_cancel]
    unfold gapDeficit
    push_cast
    ring
  have he : d+ -s/6+s/6 = d := by ring
  have h := Critical.point_probability hf (he.symm ▸ hd : 0 < d+ -s/6+s/6) hh
  rwa [he] at h

theorem distance_concentration (hf : Profile f s) {ε : ℝ} (he : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ n in atTop,
      (((sets n f).filter fun A => ε ≤ |missing f n A.card-π^2/6|).card:ℝ) ≤
        2*(sets n f).card*exp (-v*size (layer 1 n)) := by
  obtain ⟨v,hv,hb⟩ := Critical.typical hf (by positivity : 0 < ε/2)
  refine ⟨v,hv,?_⟩
  have ht := ((maximum_limit hf).add_const (s/6)).abs
  rw [show -s/6+s/6 = 0 by ring,abs_zero] at ht
  filter_upwards [hb,ht.eventually (gt_mem_nhds (by positivity : 0 < ε/2)),
    (layer_limit one_pos).eventually positive] with n hn hh hp
  apply le_trans _ hn
  apply Nat.cast_le.mpr
  apply card_le_card
  intro A ha
  obtain ⟨hA,hx⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨hA,?_⟩
  let K := layer 1 n
  have heq : deficit K A = gapDeficit K A.card := by
    have h1 : 0 < (K:ℝ) := hp.1
    have h2 : 0 < log K := hp.2
    unfold deficit size gapDeficit unit
    field_simp
    ring
  rw [missing_eq] at hx
  change ε/2 ≤ |deficit K A+s/6-π^2/6|
  rw [heq]
  obtain ⟨hh1,hh2⟩ := abs_lt.mp hh
  rcases le_abs.mp hx with h|h
  · exact le_abs.mpr (Or.inl (by linarith))
  · exact le_abs.mpr (Or.inr (by linarith))

end RulerInterval.Critical
#print axioms RulerInterval.Critical.distance_probability
#print axioms RulerInterval.Critical.distance_concentration
