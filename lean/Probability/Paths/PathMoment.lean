import Probability.Euler.TourFiber
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open Classical Finset
namespace TourFiber
namespace Network
variable {P O I V C U D : Type} (N : Network P O I V C)

/-- An arc list names both endpoint slots of every traversed arc.
    nextFrom / nextTo describe just the *internal* transitions of the paths. -/
structure Trace (O I U D : Type) where
  outSlot : U ↪ O
  inSlot : U ↪ I
  nextFrom : D ↪ U
  nextTo : D ↪ U

def Matches (t : Trace O I U D) (s : N.Experiment) : Prop :=
  (∀ u, s.1.val (t.outSlot u) = t.inSlot u) ∧
  (∀ d, s.2.val (t.inSlot (t.nextFrom d)) = t.outSlot (t.nextTo d))

def Trace.charge (t : Trace O I U D) [Fintype O] [Fintype I] [Fintype V] [Fintype C]
    (row : O → C) (dst : I → V) : ℕ :=
  cost row (Set.range t.outSlot) * cost dst (Set.range (t.inSlot ∘ t.nextFrom))

def traceEquiv (t : Trace O I U D) (s : N.Experiment) (h : N.Matches t s) :
    {e : N.Experiment // N.Matches t e} ≃
    {a : Maps N.row N.col // ∀ x ∈ Set.range t.outSlot, a.val x = s.1.val x} ×
    {b : Maps N.dst N.src // ∀ x ∈ Set.range (t.inSlot ∘ t.nextFrom), b.val x = s.2.val x} where
  toFun e :=
    (⟨e.val.1, by
      rintro _ ⟨u,rfl⟩
      exact (e.property.1 u).trans (h.1 u).symm⟩,
     ⟨e.val.2, by
      rintro _ ⟨d,rfl⟩
      exact (e.property.2 d).trans (h.2 d).symm⟩)
  invFun a :=
    ⟨(a.1.val,a.2.val),
     fun u => (a.1.property _ ⟨u,rfl⟩).trans (h.1 u),
     fun d => (a.2.property _ ⟨d,rfl⟩).trans (h.2 d)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype O] [Fintype I] [Fintype V] [Fintype C]

theorem trace_count (t : Trace O I U D) (s : N.Experiment) (h : N.Matches t s) :
    Nat.card {e : N.Experiment // N.Matches t e} * t.charge N.row N.dst =
      Nat.card N.Experiment := by
  rw [Nat.card_congr (N.traceEquiv t s h), Nat.card_prod, Trace.charge, mul_mul_mul_comm,
    conditioned_count, conditioned_count, Nat.card_prod]

theorem trace_le (t : Trace O I U D) :
    Nat.card {e : N.Experiment // N.Matches t e} * t.charge N.row N.dst ≤
      Nat.card N.Experiment := by
  by_cases h : ∃ s, N.Matches t s
  · obtain ⟨s,h⟩ := h
    exact (N.trace_count t s h).le
  · haveI : IsEmpty {e : N.Experiment // N.Matches t e} := ⟨fun e => h ⟨_,e.property⟩⟩
    simp
#print axioms trace_count
#print axioms trace_le
end Network

/-- Double count incidences. No independence of the events is assumed. -/
theorem incidence {Ω A : Type} [Fintype Ω] [Fintype A]
    (event : Ω → Prop) (occ : Ω → A → Prop) (L : ℕ)
    (h : ∀ s, event s → L ≤ Nat.card {a // occ s a}) :
    Nat.card {s // event s} * L ≤ ∑ a, Nat.card {s // occ s a} := by
  simp only [Nat.card_eq_fintype_card]
  have iso : (Σ s, {a // occ s a}) ≃ (Σ a, {s // occ s a}) :=
    { toFun := fun ⟨s,a,ha⟩ => ⟨a,s,ha⟩
      invFun := fun ⟨a,s,ha⟩ => ⟨s,a,ha⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_sigma, ← Fintype.card_congr iso, Fintype.card_sigma]
  rw [Fintype.card_subtype, ← Finset.sum_const_nat (s := univ.filter event)
    (f := fun _ => L) (m := L) (by intro; intro; rfl)]
  apply le_trans _ (Finset.sum_le_sum_of_subset (Finset.filter_subset event univ))
  apply Finset.sum_le_sum
  intro s hs
  simpa only [Nat.card_eq_fintype_card] using h s (mem_filter.mp hs).2

namespace Network
variable {P O I V C U D : Type} (N : Network P O I V C)
variable [Fintype O] [Fintype I] [Fintype V] [Fintype C]

theorem labeled_bound {L : Type} [Fintype L] (u d : L → Type)
    (labels : ∀ l, Trace O I (u l) (d l))
    (B : ℝ) (hB : 0 ≤ B)
    (hcost : ∀ l, 1 ≤ B * ((labels l).charge N.row N.dst : ℝ)) :
    (∑ l, (Nat.card {s : N.Experiment // N.Matches (labels l) s} : ℝ)) ≤
      Nat.card N.Experiment * (Fintype.card L * B) := by
  calc
    _ ≤ ∑ _l : L, (Nat.card N.Experiment : ℝ) * B := by
      apply sum_le_sum
      intro l _
      let n := Nat.card {s : N.Experiment // N.Matches (labels l) s}
      let k := (labels l).charge N.row N.dst
      have ht : (n : ℝ) * k ≤ Nat.card N.Experiment := by
        rw [← Nat.cast_mul, Nat.cast_le]
        exact N.trace_le _
      calc
        (n : ℝ) ≤ n * (B * k) := le_mul_of_one_le_right (Nat.cast_nonneg _) (hcost l)
        _ = (n * (k : ℝ)) * B := by rw [mul_comm B, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right ht hB
    _ = _ := by simp [mul_left_comm]

/-- Moment method on labelled slots. For each unlabelled tuple the
parameter B bounds one labelled trace probability by its explicit charge.
The condition on labels counts choices of slots, not successful outcomes. -/
theorem moment_transfer {X : Type} [Fintype X] (r L : ℕ)
    (label : (Fin r → X) → Type) [∀ t, Fintype (label t)]
    (u d : (Fin r → X) → Type)
    (trace : ∀ t, label t → Trace O I (u t) (d t))
    (event : N.Experiment → Prop)
    (many : ∀ s, event s → L ≤ Nat.card
      {a : Σ t, label t // N.Matches (trace a.1 a.2) s})
    (w : X → ℝ) (B : (Fin r → X) → ℝ) (err : ℝ)
    (hB : ∀ t, 0 ≤ B t)
    (hcost : ∀ t l, 1 ≤ B t * ((trace t l).charge N.row N.dst : ℝ))
    (slots : ∀ t, (Fintype.card (label t) : ℝ) * B t ≤ err * ∏ i, w (t i)) :
    (Nat.card {s // event s} : ℝ) * L ≤
      Nat.card N.Experiment * (err * (∑ x, w x)^r) := by
  have h := incidence event (fun s (a : Σ t, label t) =>
    N.Matches (trace a.1 a.2) s) L many
  rw [Fintype.sum_sigma] at h
  calc
    _ ≤ ∑ t, ∑ l : label t, (Nat.card {s // N.Matches (trace t l) s} : ℝ) := by
      simpa only [Nat.cast_sum, Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr h
    _ ≤ ∑ t : Fin r → X, (Nat.card N.Experiment : ℝ) * (err * ∏ i, w (t i)) := by
      apply sum_le_sum
      intro t _
      exact (N.labeled_bound (fun _ => u t) (fun _ => d t) (trace t) (B t)
        (hB t) (hcost t)).trans (mul_le_mul_of_nonneg_left (slots t) (Nat.cast_nonneg _))
    _ = _ := by rw [← mul_sum, ← mul_sum, Fintype.sum_pow]

#print axioms moment_transfer
end Network
end TourFiber
