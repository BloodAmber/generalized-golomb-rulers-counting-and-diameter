import Probability.Paths.PackingTransfer
import Probability.Paths.TraceWeight

noncomputable section
open Classical Finset ArcPacking DisjointArcs
namespace TourFiber.Network
variable {m : ℕ} [NeZero m] {V C O I X : Type}
variable (N : Network (ZMod m) O I V C)
variable (L : X → ℕ) (x y : ∀ t, Fin (L t) → V)
variable [Fintype X] [Fintype O] [Fintype I]

abbrev Witness (r : ℕ) := Σ t : Fin r → X, N.Labels (tails L x t) (tails L y t)
def realizes {r : ℕ} (s : N.Experiment) (z : N.Witness L x y r) :=
  N.Matches (N.toTrace (a (L ∘ z.1)) (b (L ∘ z.1)) z.2) s

theorem many_hits (hnext : ∀ p, N.next p = p + 1) (pos : ∀ t, 1 ≤ L t)
    {s : N.Experiment} {w : ZMod m → V} (reads : N.Reads w s)
    (weight : V → ℕ) (hw : ∀ p, 0 < weight (w p))
    (d q r : ℕ) (hd : 0 < d) (hq : q ≤ m) (bad : Finset (ZMod m))
    (cover : ∀ p ∈ hitStarts (weight ∘ w) d q,
      Disjoint (cyclicArc p (hitLength (weight ∘ w) d q p)) bad →
      ∃ t, hitLength (weight ∘ w) d q p = L t ∧
        ∀ k : Fin (L t), w (p + k.val) = x t k ∧ w (p + k.val + 1) = y t k) :
    ((hitStarts (weight ∘ w) d q).card - q * bad.card - 2*q*r)^r ≤
      Nat.card {z : N.Witness L x y r // N.realizes L x y s z} := by
  obtain ⟨spec, lower, _⟩ := section3_disjoint_tuples_lower_bound
    (weight ∘ w) hw d q r hd bad
  let iso : {z : N.Witness L x y r // N.realizes L x y s z} ≃
      Σ t : Fin r → X, N.Matched L x y s t :=
    { toFun := fun ⟨⟨t,l⟩,h⟩ => ⟨t,l,h⟩
      invFun := fun ⟨t,l,h⟩ => ⟨⟨t,l⟩,h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr iso, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine lower.trans ((N.packing_to_labels L x y hnext pos reads _ _ ?_ ?_ r).trans ?_)
  · intro p hp
    have e := spec p (mem_filter.mp hp).1
    exact ⟨e.1,e.2.1.trans hq⟩
  · intro p hp
    exact cover p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  · simp only [Nat.card_eq_fintype_card, le_refl]

#print axioms many_hits

variable [Fintype V] [Fintype C]
def pathWeight (t : X) : ℝ :=
  ∏ k : Fin (L t - 1), (N.degree (y t ⟨k.val, by omega⟩) : ℝ)⁻¹

private theorem loss_le {k n : ℕ} {d : ℝ} (h : k ≤ n) (hd : 0 < d)
    (hn : 0 < 1 - (n : ℝ)^2 / d) :
    0 < 1 - (k : ℝ)^2 / d ∧ loss k d ≤ loss n d := by
  have hle : 1 - (n : ℝ)^2 / d ≤ 1 - (k : ℝ)^2 / d := by gcongr
  exact ⟨hn.trans_le hle, by simpa [loss, one_div] using one_div_le_one_div_of_le hn hle⟩

omit [NeZero m] in
/-- Incidence estimate for a catalogue of vertex paths in a slot network.
The two losses are charged once for the entire tuple. -/
theorem joint_bound (r q J : ℕ) (event : N.Experiment → Prop)
    (many : ∀ s, event s → J ≤ Nat.card {z : N.Witness L x y r // N.realizes L x y s z})
    (hL : ∀ t, L t ≤ q) (hs : N.BalancedCells)
    (R B : ℝ) (hr : 0 < R) (hb : 0 < B)
    (hc : ∀ t k, N.cellSize (N.block (x t k) (y t k)) = 1 ∨
      R ≤ (N.cellSize (N.block (x t k) (y t k)) : ℝ))
    (hd : ∀ t (k : Fin (L t - 1)), B ≤ (N.degree (y t ⟨k.val, by omega⟩) : ℝ))
    (hu : 0 < 1 - ((r*q : ℕ) : ℝ)^2 / R)
    (hv : 0 < 1 - ((r*q : ℕ) : ℝ)^2 / B) :
    (Nat.card {s // event s} : ℝ) * J ≤ Nat.card N.Experiment *
      (loss (r*q) R * loss (r*q) B * (∑ t, N.pathWeight L y t)^r) := by
  have h := incidence event (N.realizes L x y (r:=r)) J many
  unfold Witness at h
  rw [Fintype.sum_sigma] at h
  have realh := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_sum, Nat.cast_mul] at realh
  refine realh.trans ?_
  rw [Fintype.sum_pow, mul_sum, mul_sum]
  apply sum_le_sum
  intro t _
  have u := loss_le (card_U_le (L ∘ t) (fun i => hL _)) hr hu
  have v := loss_le (card_D_le (L ∘ t) (fun i => hL _)) hb hv
  refine (N.sum_trace_bound (tails L x t) (tails L y t) (a _) (b _) R B hr hb hs
    (fun z => hc (t z.1) z.2) (fun z => hd (t z.1) z.2) u.1 v.1).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [show (∏ d : D (L ∘ t), (N.degree (tails L y t (a (L ∘ t) d)) : ℝ)⁻¹) =
      ∏ i, N.pathWeight L y (t i) by unfold D; rw [Fintype.prod_sigma]; rfl]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => by
    unfold pathWeight
    exact prod_nonneg fun _ _ => by positivity)
  exact mul_le_mul u.2 v.2 (inv_nonneg.mpr v.1.le) (inv_nonneg.mpr hu.le)

#print axioms joint_bound
end TourFiber.Network
