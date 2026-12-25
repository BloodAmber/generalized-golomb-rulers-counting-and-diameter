import Diameter.Linear.ShortTail
import Diameter.Linear.TinyCount

noncomputable section
open Classical Finset TourFiber Greedy
namespace LMGraph
variable {K t : ℕ} (hK : 2 ≤ K) (b U m : ℕ) [NeZero m]
local notation "G" => graph hK t b U
local notation "N" => Rectangles.network (graph hK t b U) m

def fails (d : ℕ) (s : (N).Experiment) : Prop :=
  ∃ x, (N).Reads x s ∧ d-1 ≤ (segSums (Network.readGaps weight x)).count d

lemma marginal {X Y : Type} [Finite X] [Finite Y] (P : X × Y → Prop) (B : Finset Y)
    (δ : ℝ) (h0 : 0 ≤ δ) (h : ∀ s, P s → s.2 ∈ B)
    (hb : (B.card : ℝ) ≤ Nat.card Y * δ) :
    (Nat.card {s // P s} : ℝ) / Nat.card (X × Y) ≤ δ := by
  let f : {s // P s} → X × B := fun s => (s.val.1,⟨s.val.2,h s.val s.property⟩)
  have hi : Function.Injective f := by
    intro s t he
    exact Subtype.ext (Prod.ext (congrArg (fun z : X × B => z.1) he) (congrArg (fun z : X × B => z.2.val) he))
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α:=↥B), Fintype.card_coe] at hc
  by_cases hz : Nat.card (X × Y) = 0
  · simpa [hz] using h0
  rw [div_le_iff₀ (by positivity)]
  refine ((Nat.cast_le (α:=ℝ)).mpr hc).trans ?_
  rw [Nat.card_prod, Nat.cast_mul, Nat.cast_mul, mul_comm δ, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

lemma in_level {X Y C : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq C]
    (a : X → C) (b : Y → C) (A : Finset X) (P : X → Y → Prop)
    (p : Maps a b) (k : ℕ) (h : k ≤ (Match.hits A P p).card) :
    p ∈ Match.level A P a b k := mem_filter.mpr ⟨mem_univ _,h⟩

lemma short_event {u : ℕ} (hu : u ≤ U) (huK : u ≤ K)
    (s : (N).Experiment) (h : fails (t:=t) hK b U m (K+3+u) s) :
    s.2 ∈ overload (t:=t) hK b U u := by
  obtain ⟨x,hr,hx⟩ := h
  have hh := hx.trans (short_count (t:=t) hK b U m hu huK hr)
  have he : max 1 (2*u) ≤ (Match.hits (eligible hK b U u) (triple hK b U u) s.2).card := by omega
  exact in_level (incoming (t:=t) hK b U) (outgoing (t:=t) hK b U)
    (eligible (t:=t) hK b U u) (triple (t:=t) hK b U u) s.2 (max 1 (2*u)) he

#print axioms marginal
#print axioms short_event
end LMGraph
