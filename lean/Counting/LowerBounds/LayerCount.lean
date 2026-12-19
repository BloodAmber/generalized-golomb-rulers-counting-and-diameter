import Counting.LowerBounds.LayerRulers
import Counting.LowerBounds.ShannonCount

noncomputable section
namespace RulerInterval.Layers
open Finset Greedy Adjacency Saturation Blend
variable {I : Finset ℕ} {k s a x y z : ℕ} {g : List ℕ}
variable {B : Finset ℕ} {w : ℕ → ℝ} {L : ℕ}
local notation "J" => Icc L (k+s)
local notation "E" => edgeMix B w
local notation "P" => kernel J B w
local notation "M" => degree J B w
open Shannon Real RulerScaling WordMass
variable {i : ℕ} {W : ℕ → List ℕ → ℝ} {t : ℝ}

open ExactRuler Marks Classical

lemma Profile.flux (h : Profile k s L B w) (hy : y ∈ J) (x : ℕ) :
    M y * P y x = E y x := mul_div_cancel₀ _ (h.mass hy).1.ne'

lemma Profile.invariant (h : Profile k s L B w) (y : ℕ) (_hy : y ∈ J) :
    (∑ x ∈ J, M x * P x y) = M y := by
  unfold degree
  refine sum_congr rfl fun x hx => ?_
  rw [show (∑ z ∈ J, E x z) * P x y = E x y from h.flux hx y]
  unfold edgeMix
  refine sum_congr rfl fun b _ => ?_
  simp only [block,Nat.add_comm x y,and_left_comm]

theorem Profile.count (h : Profile k s L B w) (hw : Law J P W) {n m : ℕ}
    {c η δ : ℝ} (hc : 1/2 ≤ c) (hu : c < 1) (he : 0 < η)
    (hs : ∀ a ∈ Ioc k n, (1+η)*c*a+1 < (a:ℝ))
    (hspan : c*(∑ i ∈ J, M i * i) < n)
    (visits : ∀ i ∈ J, ∃ S : Finset (List ℕ), S ⊆ words J m ∧
      (∀ g ∈ S, AdjOk (k+1) g) ∧ (∀ g ∈ S, ∀ j ∈ J, (g.count j:ℝ) ≤ c*M j) ∧
      1-δ ≤ ∑ g ∈ S, W i g) :
    (m:ℝ) * flowEntropy J M E ≤ (∑ i ∈ J, M i) *
      (log (sets n lmCap).card + 1 +
       (δ + n*exp (-(((1+η)*log (1+η)-η)*(c*k)/2)))*(m*log (k+s:ℕ))) := by
  have hn : 1 ≤ (sets n lmCap).card :=
    card_pos.mpr ⟨∅,by simp [sets,Marks.sorted,Marks.differences]⟩
  have hsize : (J).card ≤ k+s := by rw [Nat.card_Icc]; have := h.low; omega
  refine hw.count (fun _ hi j _ => h.flux hi j) h.invariant
    (fun _ hi => (h.mass hi).1.le) hn (by have := h.pos; omega) hsize ?_
  intro i hi
  obtain ⟨S,hS,ha,hv,hm⟩ := visits i hi
  let bad := fun g => ∃ a ∈ Ioc k n, a ≤ (segSums g).count a
  let G := S.filter (fun g => ¬bad g)
  have hg (g) (hh : g ∈ G) := mem_filter.mp hh
  have letters (g) (hh : g ∈ S) := (mem_words.mp (hS hh)).1
  refine ⟨G,fun g hh => hS (hg g hh).1,?_,?_⟩
  · have hd := h.discard hw hi hc he n m hs (S.filter bad) (fun g hh =>
      letters g (mem_filter.mp hh).1) (fun _ hh => (mem_words.mp (hS (mem_filter.mp hh).1)).2)
      (fun g hh => ha g (mem_filter.mp hh).1) (fun g hh => hv g (mem_filter.mp hh).1)
      (fun g hh => (mem_filter.mp hh).2)
    have hsplit : (∑ g ∈ S.filter bad, W i g) + ∑ g ∈ G, W i g = ∑ g ∈ S, W i g :=
      sum_filter_add_sum_filter_not S bad (W i)
    linarith
  have hsub : G.image marks ⊆ sets n lmCap := by
    intro A hh
    obtain ⟨g,hg',rfl⟩ := mem_image.mp hh
    obtain ⟨hx,hn⟩ := hg g hg'
    exact h.ruler (by linarith) hu hspan (letters g hx) (hv g hx) (ha g hx) hn
  have hp (g) (hh : g ∈ G) (x) (hx : x ∈ g) : 0 < x :=
    lt_of_lt_of_le h.low (mem_Icc.mp (letters g (hg g hh).1 x hx)).1
  have hinj : Set.InjOn marks (G : Set (List ℕ)) :=
    fun a ha b hb e => marks_injective (hp _ ha) (hp _ hb) e
  exact (card_image_of_injOn hinj).symm.trans_le (card_le_card hsub)

end RulerInterval.Layers
#print axioms RulerInterval.Layers.Profile.count
