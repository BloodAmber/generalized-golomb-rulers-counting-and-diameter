import Probability.Paths.SlotLabels
import Probability.Paths.PinCost

noncomputable section
open Classical Finset
namespace TourFiber
variable {U D O I V C P X Z : Type}

def loss (q : ℕ) (d : ℝ) := (1 - (q : ℝ)^2 / d)⁻¹

theorem pin_weight [Fintype U] [Fintype X] [Fintype Z]
    (f : X → Z) (e : U ↪ X) (t : U → Z) (he : ∀ u, f (e u) = t u)
    (d : ℝ) (hd : 0 < d)
    (hf : ∀ u, Nat.card {x // f x = t u} = 1 ∨ d ≤ (Nat.card {x // f x = t u} : ℝ))
    (hq : 0 < 1 - (Fintype.card U : ℝ)^2 / d) :
    1 ≤ (loss (Fintype.card U) d * ∏ u, (Nat.card {x // f x = t u} : ℝ)⁻¹) *
      (cost f (Set.range e) : ℝ) := by
  let E := Equiv.ofInjective e e.injective
  have hc : Nat.card (Set.range e) = Fintype.card U := by
    rw [← Nat.card_congr E, Nat.card_eq_fintype_card]
  have hf' : ∀ y : Set.range e, Nat.card {x // f x = f y.val} = 1 ∨
      d ≤ (Nat.card {x // f x = f y.val} : ℝ) := by
    rintro ⟨_, u, rfl⟩
    simp only [he]
    exact hf u
  have h := one_le_inv_mul_cost f (Set.range e) d hd hf' (by rwa [hc])
  have hp : (∏ u, (Nat.card {x // f x = t u} : ℝ)⁻¹) =
      ∏ x : Set.range e, (Nat.card {y // f y = f x.val} : ℝ)⁻¹ := by
    apply Fintype.prod_equiv E
    intro u
    rw [← he u]
    rfl
  rw [hc] at h
  have hi : Set.fintypeRange e = @Subtype.fintype X (Membership.mem (Set.range e)) (fun a => Classical.propDecidable (a ∈ Set.range e)) _ :=
    Subsingleton.elim _ _
  rw [hp, hi]
  exact h

namespace Network
variable (N : Network P O I V C) [Fintype O] [Fintype I]
  [Fintype V] [Fintype C] [Fintype U] [Fintype D]

def degree (v : V) := Nat.card {i // N.dst i = v}

theorem trace_weight (x y : U → V) (a b : D ↪ U) (l : N.Labels x y)
    (R B : ℝ) (hr : 0 < R) (hb : 0 < B)
    (hc : ∀ u, N.cellSize (N.block (x u) (y u)) = 1 ∨
      R ≤ (N.cellSize (N.block (x u) (y u)) : ℝ))
    (hd : ∀ d, B ≤ (N.degree (y (a d)) : ℝ))
    (hu : 0 < 1 - (Fintype.card U : ℝ)^2 / R)
    (hv : 0 < 1 - (Fintype.card D : ℝ)^2 / B) :
    1 ≤ ((loss (Fintype.card U) R *
      ∏ u, (N.cellSize (N.block (x u) (y u)) : ℝ)⁻¹) *
      (loss (Fintype.card D) B * ∏ d, (N.degree (y (a d)) : ℝ)⁻¹)) *
        ((N.toTrace a b l).charge N.row N.dst : ℝ) := by
  have h1 := pin_weight N.row l.1.val (fun u => N.block (x u) (y u))
    (fun u => congrArg Prod.snd (l.1.property u)) R hr hc hu
  have h2 := pin_weight N.dst (a.trans l.2.val) (fun d => y (a d))
    (fun d => congrArg Prod.fst (l.2.property (a d))) B hb (fun d => Or.inr (hd d)) hv
  rw [Trace.charge, Nat.cast_mul, mul_mul_mul_comm]
  exact one_le_mul_of_one_le_of_one_le h1 h2

#print axioms trace_weight

theorem sum_trace_bound (x y : U → V) (a b : D ↪ U)
    (R B : ℝ) (hr : 0 < R) (hb : 0 < B) (hs : N.BalancedCells)
    (hc : ∀ u, N.cellSize (N.block (x u) (y u)) = 1 ∨
      R ≤ (N.cellSize (N.block (x u) (y u)) : ℝ))
    (hd : ∀ d, B ≤ (N.degree (y (a d)) : ℝ))
    (hu : 0 < 1 - (Fintype.card U : ℝ)^2 / R)
    (hv : 0 < 1 - (Fintype.card D : ℝ)^2 / B) :
    (∑ l : N.Labels x y, (Nat.card {s // N.Matches (N.toTrace a b l) s} : ℝ)) ≤
      Nat.card N.Experiment * (loss (Fintype.card U) R * loss (Fintype.card D) B *
        ∏ d, (N.degree (y (a d)) : ℝ)⁻¹) := by
  have lu : 0 < loss (Fintype.card U) R := inv_pos.mpr hu
  have lv : 0 < loss (Fintype.card D) B := inv_pos.mpr hv
  refine (N.labeled_bound (fun _ => U) (fun _ => D) (N.toTrace (x:=x) (y:=y) a b)
    _ ?_ (fun l => N.trace_weight x y a b l R B hr hb hc hd hu hv)).trans ?_
  · exact mul_nonneg (mul_nonneg lu.le (prod_nonneg fun _ _ => by positivity))
      (mul_nonneg lv.le (prod_nonneg fun _ _ => by positivity))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h : (Fintype.card (N.Labels x y) : ℝ) ≤
      ∏ u, (N.cellSize (N.block (x u) (y u)) : ℝ) := by
    have e := N.labels_bound hs x y
    rw [Nat.card_eq_fintype_card] at e
    exact_mod_cast e
  rw [prod_inv_distrib]
  generalize (∏ u, (N.cellSize (N.block (x u) (y u)) : ℝ)) = z at *
  have hz : 0 ≤ z := (Nat.cast_nonneg _).trans h
  have t : (Fintype.card (N.Labels x y) : ℝ) * z⁻¹ ≤ 1 := by
    rcases hz.eq_or_lt with rfl | hp
    · simp
    · rw [← div_eq_mul_inv]
      exact (div_le_one hp).mpr h
  have hdeg : 0 ≤ ∏ d, (N.degree (y (a d)) : ℝ)⁻¹ :=
    prod_nonneg fun _ _ => by positivity
  exact le_trans (le_of_eq (by ring))
    (mul_le_of_le_one_left (mul_nonneg (mul_nonneg lu.le lv.le) hdeg) t)

#print axioms sum_trace_bound
end Network
end TourFiber
